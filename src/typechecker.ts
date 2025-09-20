import type {
  DeclFun,
  Program,
  Type,
  Expr,
  TypeFun,
  TypeRecord,
  TypeVariant,
  TypeSum,
  TypeList,
  TypeTuple,
  TypeRef,
  TypeTop,
  TypeBottom,
  Variant,
  PatternVariant,
} from "./ast";

class TypeChecker {
  private symbolTable = new Map<string, Type>();

  private isSubtype(actual: Type, expected: Type): boolean {
    return this.isSubtypeInternal(actual, expected);
  }

  private isSubtypeInternal(actual: Type, expected: Type): boolean {
    // Handle bottom type - can be subtype of anything
    if (actual.type === "TypeBottom") return true;

    // Handle top type - can be supertype of anything
    if (expected.type === "TypeTop") return true;

    // Handle auto types
    if (actual.type === "TypeAuto" || expected.type === "TypeAuto") return true;

    // Structural subtyping for functions
    if (expected.type === "TypeFun" && actual.type === "TypeFun") {
      const expectedFn = expected as TypeFun;
      const actualFn = actual as TypeFun;

      // Contravariance for parameters, covariance for return type
      if (
        actualFn.parametersTypes.length !== expectedFn.parametersTypes.length
      ) {
        return false;
      }

      for (let i = 0; i < actualFn.parametersTypes.length; i++) {
        // For contravariance: expected parameter should be a subtype of actual parameter
        if (
          !this.isSubtypeInternal(
            expectedFn.parametersTypes[i],
            actualFn.parametersTypes[i]
          )
        ) {
          return false;
        }
      }

      return this.isSubtypeInternal(actualFn.returnType, expectedFn.returnType);
    }

    // Structural subtyping for records
    if (expected.type === "TypeRecord" && actual.type === "TypeRecord") {
      const expectedRecord = expected as TypeRecord;
      const actualRecord = actual as TypeRecord;

      // Actual record must have at least all fields from expected record
      for (const expectedField of expectedRecord.fieldTypes) {
        const actualField = actualRecord.fieldTypes.find(
          (f) => f.label === expectedField.label
        );
        if (!actualField) {
          throw this.error("ERROR_UNEXPECTED_SUBTYPE");
        }
        if (
          !this.isSubtypeInternal(
            actualField.fieldType,
            expectedField.fieldType
          )
        ) {
          throw this.error("ERROR_UNEXPECTED_SUBTYPE");
        }
      }
      return true;
    }

    // Top type is a subtype of any type
    if (actual.type === "TypeTop") {
      return true;
    }

    // Structural subtyping for variants
    if (expected.type === "TypeVariant" && actual.type === "TypeVariant") {
      const expectedVariant = expected as TypeVariant;
      const actualVariant = actual as TypeVariant;

      // Actual variant must have all labels from expected variant
      for (const expectedField of expectedVariant.fieldTypes) {
        const actualField = actualVariant.fieldTypes.find(
          (f) => f.label === expectedField.label
        );
        if (!actualField) {
          throw this.error("ERROR_UNEXPECTED_SUBTYPE");
        }
        if (expectedField.fieldType && actualField.fieldType) {
          if (
            !this.isSubtypeInternal(
              actualField.fieldType,
              expectedField.fieldType
            )
          ) {
            throw this.error("ERROR_UNEXPECTED_SUBTYPE");
          }
        }
      }
      return true;
    }

    // Structural subtyping for sum types
    if (expected.type === "TypeSum" && actual.type === "TypeSum") {
      const expectedSum = expected as TypeSum;
      const actualSum = actual as TypeSum;

      return (
        this.isSubtypeInternal(actualSum.left, expectedSum.left) &&
        this.isSubtypeInternal(actualSum.right, expectedSum.right)
      );
    }

    // Structural subtyping for lists
    if (expected.type === "TypeList" && actual.type === "TypeList") {
      const expectedList = expected as TypeList;
      const actualList = actual as TypeList;

      return this.isSubtypeInternal(
        actualList.elementType,
        expectedList.elementType
      );
    }

    // Structural subtyping for tuples
    if (expected.type === "TypeTuple" && actual.type === "TypeTuple") {
      const expectedTuple = expected as TypeTuple;
      const actualTuple = actual as TypeTuple;

      if (actualTuple.types.length !== expectedTuple.types.length) {
        return false;
      }

      for (let i = 0; i < actualTuple.types.length; i++) {
        if (
          !this.isSubtypeInternal(actualTuple.types[i], expectedTuple.types[i])
        ) {
          return false;
        }
      }
      return true;
    }

    // Structural subtyping for references
    if (expected.type === "TypeRef" && actual.type === "TypeRef") {
      const expectedRef = expected as TypeRef;
      const actualRef = actual as TypeRef;

      return this.isSubtypeInternal(
        actualRef.referredType,
        expectedRef.referredType
      );
    }

    // Exact type match (after structural subtyping)
    if (actual.type === expected.type) {
      return this.checkTypeMatch(actual, expected);
    }

    // Top type is a subtype of any type (except when expected is Top, which is handled above)
    if (
      (actual as any).type === "TypeTop" &&
      (expected as any).type !== "TypeTop"
    ) {
      return true;
    }

    return false;
  }

  private checkTypeMatch(actual: Type, expected: Type): boolean {
    if (actual.type === "TypeAuto" || expected.type === "TypeAuto") return true;
    if (actual.type !== expected.type) return false;

    if (actual.type === "TypeFun") {
      const expectedFn = expected as {
        type: "TypeFun";
        parametersTypes: Type[];
        returnType: Type;
      };
      const actualFn = actual as typeof expectedFn;

      return (
        actualFn.parametersTypes.length === 1 &&
        expectedFn.parametersTypes.length === 1 &&
        this.checkTypeMatch(
          actualFn.parametersTypes[0],
          expectedFn.parametersTypes[0]
        ) &&
        this.checkTypeMatch(actualFn.returnType, expectedFn.returnType)
      );
    }

    if (actual.type === "TypeTuple") {
      const expectedTuple = expected as { type: "TypeTuple"; types: Type[] };
      const actualTuple = actual as typeof expectedTuple;

      return (
        actualTuple.types.length === 2 &&
        expectedTuple.types.length === 2 &&
        this.checkTypeMatch(actualTuple.types[0], expectedTuple.types[0]) &&
        this.checkTypeMatch(actualTuple.types[1], expectedTuple.types[1])
      );
    }

    if (actual.type === "TypeSum") {
      const actualSum = actual as { type: "TypeSum"; left: Type; right: Type };
      const expectedSum = expected as {
        type: "TypeSum";
        left: Type;
        right: Type;
      };
      return (
        this.checkTypeMatch(actualSum.left, expectedSum.left) &&
        this.checkTypeMatch(actualSum.right, expectedSum.right)
      );
    }

    if (actual.type === "TypeList") {
      const actualList = actual as { type: "TypeList"; elementType: Type };
      const expectedList = expected as { type: "TypeList"; elementType: Type };
      return this.checkTypeMatch(
        actualList.elementType,
        expectedList.elementType
      );
    }

    if (actual.type === "TypeRecord") {
      const expectedRecord = expected as {
        type: "TypeRecord";
        fieldTypes: Array<{
          type: "RecordFieldType";
          label: string;
          fieldType: Type;
        }>;
      };
      const actualRecord = actual as typeof expectedRecord;

      // Check for missing fields
      for (const expectedField of expectedRecord.fieldTypes) {
        if (
          !actualRecord.fieldTypes.some((f) => f.label === expectedField.label)
        ) {
          throw this.error("ERROR_MISSING_RECORD_FIELDS");
        }
      }

      // Check for unexpected fields
      for (const actualField of actualRecord.fieldTypes) {
        if (
          !expectedRecord.fieldTypes.some((f) => f.label === actualField.label)
        ) {
          throw this.error("ERROR_UNEXPECTED_RECORD_FIELDS");
        }
      }

      // Check field types match
      return actualRecord.fieldTypes.every((actualField) => {
        const expectedField = expectedRecord.fieldTypes.find(
          (f) => f.label === actualField.label
        )!;
        return this.checkTypeMatch(
          actualField.fieldType,
          expectedField.fieldType
        );
      });
    }

    if (actual.type === "TypeVariant") {
      const expectedVariant = expected as {
        type: "TypeVariant";
        fieldTypes: Array<{
          type: "VariantFieldType";
          label: string;
          fieldType?: Type;
        }>;
      };
      const actualVariant = actual as typeof expectedVariant;

      // Check that all actual field types match expected ones
      for (const actualField of actualVariant.fieldTypes) {
        const expectedField = expectedVariant.fieldTypes.find(
          (f) => f.label === actualField.label
        );
        if (!expectedField) {
          throw this.error("ERROR_UNEXPECTED_VARIANT_LABEL");
        }
        if (actualField.fieldType && expectedField.fieldType) {
          if (
            !this.checkTypeMatch(actualField.fieldType, expectedField.fieldType)
          ) {
            throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
          }
        }
      }
      return true;
    }

    return true;
  }

  private requireType(
    expr: Expr,
    expectedType: Type,
    scope: Map<string, Type>
  ): void {
    const actualType = this.inferType(expr, scope, expectedType);
    if (!this.isSubtype(actualType, expectedType)) {
      throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
    }
  }

  private error(code: string, msg?: string): Error {
    const error = new Error(msg || code);
    (error as any)["code"] = code;
    return error;
  }

  private inferType(
    expr: Expr,
    scope: Map<string, Type>,
    expectedType?: Type
  ): Type {
    switch (expr.type) {
      case "ConstBool":
        // If expected type is Top, return Top
        if (expectedType && expectedType.type === "TypeTop") {
          return { type: "TypeTop" };
        }
        return { type: "TypeBool" };

      case "ConstInt":
      case "Succ":
        if (expr.type === "Succ") {
          this.requireType(expr.expr, { type: "TypeNat" }, scope);
        }
        // If expected type is Bottom, return Bottom
        if (expectedType && expectedType.type === "TypeBottom") {
          return { type: "TypeBottom" };
        }
        // If expected type is Top, return Top
        if (expectedType && expectedType.type === "TypeTop") {
          return { type: "TypeTop" };
        }
        return { type: "TypeNat" };

      case "Unit":
        // If expected type is Top, return Top
        if (expectedType && expectedType.type === "TypeTop") {
          return { type: "TypeTop" };
        }
        // If expected type is Bottom, return Bottom
        if (expectedType && expectedType.type === "TypeBottom") {
          return { type: "TypeBottom" };
        }
        return { type: "TypeUnit" };

      case "Var": {
        const type = scope.get(expr.name);
        if (!type) throw this.error("ERROR_UNDEFINED_VARIABLE");
        return type;
      }

      case "NatIsZero": {
        this.requireType(expr.expr, { type: "TypeNat" }, scope);
        return { type: "TypeBool" };
      }

      case "If": {
        const savedExpectedType = expectedType;
        this.requireType(expr.condition, { type: "TypeBool" }, scope);

        expectedType = savedExpectedType;

        const thenType = this.inferType(expr.thenExpr, scope, expectedType);
        const elseType = this.inferType(expr.elseExpr, scope, expectedType);

        if (expr.thenExpr.type === "Panic") {
          expectedType = elseType;
          return this.inferType(expr.thenExpr, scope, expectedType);
        }
        if (expr.elseExpr.type === "Panic") {
          expectedType = thenType;
          return this.inferType(expr.elseExpr, scope, expectedType);
        }

        if (!this.checkTypeMatch(thenType, elseType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        expectedType = savedExpectedType;

        return thenType;
      }

      case "Abstraction": {
        if (expr.parameters.length !== 1) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_PARAMETER");
        }

        const innerScope = new Map(scope);
        const param = expr.parameters[0];

        // Extract expected parameter and return types from expected function type
        let expectedParamType = param.paramType;
        let expectedReturnType = expectedType;
        if (expectedType && expectedType.type === "TypeFun") {
          const expectedFunc = expectedType as TypeFun;
          expectedParamType = expectedFunc.parametersTypes[0];
          expectedReturnType = expectedFunc.returnType;
        }

        innerScope.set(param.name, expectedParamType);

        const bodyType = this.inferType(
          expr.returnValue,
          innerScope,
          expectedReturnType
        );
        return {
          type: "TypeFun",
          parametersTypes: [expectedParamType],
          returnType: bodyType,
        };
      }

      case "Application": {
        // If we have an expected type, use it to guide function type inference
        let funcType: Type;
        if (expectedType) {
          // Create expected function type with expected return type
          const expectedFuncType: TypeFun = {
            type: "TypeFun",
            parametersTypes: [{ type: "TypeAuto" }], // Will be inferred from argument
            returnType: expectedType,
          };
          funcType = this.inferType(expr.function, scope, expectedFuncType);
        } else {
          funcType = this.inferType(expr.function, scope);
        }

        if (funcType.type !== "TypeFun") {
          throw this.error("ERROR_NOT_A_FUNCTION");
        }

        if (expr.arguments.length !== 1) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        this.requireType(expr.arguments[0], funcType.parametersTypes[0], scope);

        let returnType = funcType.returnType;
        if (
          returnType.type === "TypeSum" &&
          (returnType.left.type === "TypeAuto" ||
            returnType.right.type === "TypeAuto")
        ) {
          // Handle ambiguous type as bottom
          returnType = {
            type: "TypeSum",
            left:
              returnType.left.type === "TypeAuto"
                ? { type: "TypeBottom" }
                : returnType.left,
            right:
              returnType.right.type === "TypeAuto"
                ? { type: "TypeBottom" }
                : returnType.right,
          };
        }
        return returnType;
      }

      case "NatRec": {
        this.requireType(expr.n, { type: "TypeNat" }, scope);
        const baseType = this.inferType(expr.initial, scope, expectedType);

        const stepType = this.inferType(expr.step, scope, expectedType);
        if (stepType.type !== "TypeFun") {
          throw this.error("ERROR_NOT_A_FUNCTION");
        }

        const expectedStepType = {
          type: "TypeFun" as const,
          parametersTypes: [{ type: "TypeNat" }],
          returnType: {
            type: "TypeFun" as const,
            parametersTypes: [baseType],
            returnType: baseType,
          },
        };

        if (!this.isSubtype(stepType, expectedStepType as Type)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        return baseType;
      }

      case "Tuple": {
        if (expr.exprs.length !== 2) {
          throw this.error("ERROR_UNEXPECTED_TUPLE");
        }

        // Extract expected element types from expected tuple type
        let expectedElementTypes: Type[] = [];
        if (expectedType && expectedType.type === "TypeTuple") {
          const expectedTuple = expectedType as TypeTuple;
          expectedElementTypes = expectedTuple.types;
        }

        const types = expr.exprs.map((e, index) =>
          this.inferType(e, scope, expectedElementTypes[index])
        );

        return {
          type: "TypeTuple",
          types: types,
        };
      }

      case "DotTuple": {
        // Create expected tuple type based on expected result type
        let expectedTupleType: Type | undefined = undefined;
        if (expectedType) {
          // Create a tuple type where the accessed element has the expected type
          const types: Type[] = [];
          for (let i = 0; i < 2; i++) {
            if (i === expr.index - 1) {
              types.push(expectedType);
            } else {
              types.push({ type: "TypeAuto" });
            }
          }
          expectedTupleType = {
            type: "TypeTuple",
            types: types,
          };
        }

        const tupleType = this.inferType(expr.expr, scope, expectedTupleType);
        if (tupleType.type !== "TypeTuple") {
          throw this.error("ERROR_NOT_A_TUPLE");
        }
        if (expr.index < 1 || expr.index > 2) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }
        return tupleType.types[expr.index - 1];
      }

      case "Let": {
        const innerScope = new Map(scope);
        for (const binding of expr.patternBindings) {
          if (binding.pattern.type !== "PatternVar") {
            throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
          }
          const rhsType = this.inferType(binding.rhs, scope, expectedType);
          innerScope.set(binding.pattern.name, rhsType);
        }
        return this.inferType(expr.body, innerScope, expectedType);
      }

      case "Inl": {
        // If we have an expected sum type, use it to guide inference
        if (expectedType && expectedType.type === "TypeSum") {
          const expectedSum = expectedType as TypeSum;
          const valueType = this.inferType(expr.expr, scope, expectedSum.left);
          return {
            type: "TypeSum",
            left: valueType,
            right: expectedSum.right,
          };
        }

        const valueType = this.inferType(expr.expr, scope, expectedType);

        // Handle ambiguous type as bottom
        if (valueType.type === "TypeAuto") {
          return {
            type: "TypeSum",
            left: { type: "TypeBottom" },
            right: { type: "TypeBottom" },
          };
        }
        return {
          type: "TypeSum",
          left: valueType,
          right: { type: "TypeBottom" },
        };
      }

      case "Inr": {
        // If we have an expected sum type, use it to guide inference
        if (expectedType && expectedType.type === "TypeSum") {
          const expectedSum = expectedType as TypeSum;
          const valueType = this.inferType(expr.expr, scope, expectedSum.right);
          return {
            type: "TypeSum",
            left: expectedSum.left,
            right: valueType,
          };
        }

        const valueType = this.inferType(expr.expr, scope, expectedType);

        // Handle ambiguous type as bottom
        if (valueType.type === "TypeAuto") {
          return {
            type: "TypeSum",
            left: { type: "TypeBottom" },
            right: { type: "TypeBottom" },
          };
        }
        return {
          type: "TypeSum",
          left: { type: "TypeBottom" },
          right: valueType,
        };
      }

      case "TypeAscription": {
        const savedExpectedType = expectedType;

        expectedType = expr.ascribedType;

        const exprType = this.inferType(expr.expr, scope, expectedType);

        expectedType = savedExpectedType;

        if (!this.checkTypeMatch(exprType, expr.ascribedType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }
        return expr.ascribedType;
      }

      case "Match": {
        if (expr.cases.length === 0) {
          throw this.error("ERROR_ILLEGAL_EMPTY_MATCHING");
        }
        const matchedType = this.inferType(expr.expr, scope, expectedType);
        if (matchedType.type === "TypeSum") {
          const hasInl = expr.cases.some(
            (c) => c.pattern.type === "PatternInl"
          );
          const hasInr = expr.cases.some(
            (c) => c.pattern.type === "PatternInr"
          );
          if (!hasInl || !hasInr) {
            throw this.error("ERROR_NONEXHAUSTIVE_MATCH_PATTERNS");
          }
        } else if (matchedType.type === "TypeList") {
          const hasEmpty = expr.cases.some(
            (c) =>
              c.pattern.type === "PatternList" &&
              c.pattern.patterns.length === 0
          );
          const hasCons = expr.cases.some(
            (c) => c.pattern.type === "PatternCons"
          );
          if (!hasEmpty || !hasCons) {
            throw this.error("ERROR_NONEXHAUSTIVE_MATCH_PATTERNS");
          }
        } else if (matchedType.type === "TypeVariant") {
          const variantType = matchedType as TypeVariant;
          // Check that all variant labels are covered
          for (const field of variantType.fieldTypes) {
            const hasPattern = expr.cases.some(
              (c) =>
                c.pattern.type === "PatternVariant" &&
                (c.pattern as PatternVariant).label === field.label
            );
            if (!hasPattern) {
              throw this.error("ERROR_NONEXHAUSTIVE_MATCH_PATTERNS");
            }
          }
        }
        let resultType: Type | null = null;
        for (const matchCase of expr.cases) {
          const innerScope = new Map(scope);
          switch (matchCase.pattern.type) {
            case "PatternInl": {
              if (matchedType.type !== "TypeSum") {
                throw this.error("ERROR_UNEXPECTED_PATTERN_FOR_TYPE");
              }
              if (matchCase.pattern.pattern.type === "PatternVar") {
                innerScope.set(
                  matchCase.pattern.pattern.name,
                  (matchedType as any).left
                );
              }
              break;
            }
            case "PatternInr": {
              if (matchedType.type !== "TypeSum") {
                throw this.error("ERROR_UNEXPECTED_PATTERN_FOR_TYPE");
              }
              if (matchCase.pattern.pattern.type === "PatternVar") {
                innerScope.set(
                  matchCase.pattern.pattern.name,
                  (matchedType as any).right
                );
              }
              break;
            }
            case "PatternVar": {
              innerScope.set(matchCase.pattern.name, matchedType);
              break;
            }
            case "PatternCons": {
              if (matchedType.type !== "TypeList") {
                throw this.error("ERROR_UNEXPECTED_PATTERN_FOR_TYPE");
              }
              if (matchCase.pattern.head.type === "PatternVar") {
                innerScope.set(
                  matchCase.pattern.head.name,
                  (matchedType as any).elementType
                );
              }
              if (matchCase.pattern.tail.type === "PatternVar") {
                innerScope.set(matchCase.pattern.tail.name, matchedType);
              }
              break;
            }
            case "PatternVariant": {
              if (matchedType.type !== "TypeVariant") {
                throw this.error("ERROR_UNEXPECTED_PATTERN_FOR_TYPE");
              }
              const variantType = matchedType as TypeVariant;
              const variantPattern = matchCase.pattern as PatternVariant;
              const field = variantType.fieldTypes.find(
                (f) => f.label === variantPattern.label
              );

              if (!field) {
                throw this.error("ERROR_UNEXPECTED_VARIANT_LABEL");
              }

              if (
                field.fieldType &&
                variantPattern.pattern &&
                variantPattern.pattern.type === "PatternVar"
              ) {
                innerScope.set(variantPattern.pattern.name, field.fieldType);
              }
              break;
            }
          }
          const caseType = this.inferType(
            matchCase.expr,
            innerScope,
            expectedType
          );
          if (caseType.type === "TypeList") {
            throw this.error("ERROR_UNEXPECTED_LIST");
          }
          if (resultType === null) {
            resultType = caseType;
          } else if (!this.checkTypeMatch(resultType, caseType)) {
            throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
          }
        }
        return resultType!;
      }

      case "List": {
        if (expr.exprs.length === 0) {
          // Use expected element type if available, otherwise use bottom
          if (expectedType && expectedType.type === "TypeList") {
            const expectedList = expectedType as TypeList;
            return { type: "TypeList", elementType: expectedList.elementType };
          }
          // Handle ambiguous type as bottom
          return { type: "TypeList", elementType: { type: "TypeBottom" } };
        }
        const elementTypes = expr.exprs.map((e) =>
          this.inferType(e, scope, expectedType)
        );
        const firstType = elementTypes[0];
        for (let i = 1; i < elementTypes.length; i++) {
          if (!this.checkTypeMatch(firstType, elementTypes[i])) {
            throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
          }
        }
        return { type: "TypeList", elementType: firstType };
      }

      case "Cons": {
        // Extract expected element type from expected list type
        let expectedElementType = expectedType;
        if (expectedType && expectedType.type === "TypeList") {
          const expectedList = expectedType as TypeList;
          expectedElementType = expectedList.elementType;
        }

        const headType = this.inferType(expr.head, scope, expectedElementType);
        let tailType = this.inferType(expr.tail, scope, {
          type: "TypeList",
          elementType: expectedElementType || headType,
        });
        if (tailType.type !== "TypeList") {
          throw this.error("ERROR_NOT_A_LIST");
        }
        if (tailType.elementType.type === "TypeAuto") {
          tailType = { type: "TypeList", elementType: headType };
        }
        if (!this.checkTypeMatch(headType, tailType.elementType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }
        return tailType;
      }

      case "ListHead": {
        const listType = this.inferType(expr.expr, scope);
        if (listType.type !== "TypeList") {
          throw this.error("ERROR_NOT_A_LIST");
        }
        if (listType.elementType.type === "TypeAuto") {
          throw this.error("ERROR_AMBIGUOUS_LIST_TYPE");
        }
        return listType.elementType;
      }

      case "ListTail": {
        const listType = this.inferType(expr.expr, scope);
        if (listType.type !== "TypeList") {
          throw this.error("ERROR_NOT_A_LIST");
        }
        return listType;
      }

      case "ListIsEmpty": {
        const listType = this.inferType(expr.expr, scope);
        if (listType.type !== "TypeList") {
          throw this.error("ERROR_NOT_A_LIST");
        }
        if (listType.elementType.type === "TypeAuto") {
          throw this.error("ERROR_AMBIGUOUS_LIST_TYPE");
        }
        return { type: "TypeBool" };
      }

      case "Sequence": {
        this.inferType(expr.expr1, scope, expectedType);
        return this.inferType(expr.expr2, scope, expectedType);
      }

      case "Record": {
        const recordType: Type = {
          type: "TypeRecord",
          fieldTypes: expr.bindings.map((binding) => ({
            type: "RecordFieldType",
            label: binding.name,
            fieldType: this.inferType(binding.expr, scope, expectedType),
          })),
        };

        return recordType;
      }

      case "DotRecord": {
        const recordType = this.inferType(expr.expr, scope, expectedType);
        if (recordType.type !== "TypeRecord") {
          throw this.error("ERROR_NOT_A_RECORD");
        }

        const field = recordType.fieldTypes.find((f) => f.label === expr.label);
        if (!field) {
          throw this.error("ERROR_UNEXPECTED_FIELD_ACCESS");
        }

        return field.fieldType;
      }

      case "Fix": {
        const funcType = this.inferType(expr.expr, scope, expectedType);
        if (funcType.type !== "TypeFun") {
          throw this.error("ERROR_NOT_A_FUNCTION");
        }

        if (funcType.parametersTypes.length !== 1) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        if (
          !this.checkTypeMatch(funcType.parametersTypes[0], funcType.returnType)
        ) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        return funcType.returnType;
      }

      case "Reference": {
        // Extract expected referred type from expected reference type
        let expectedReferredType = expectedType;
        if (expectedType && expectedType.type === "TypeRef") {
          const expectedRef = expectedType as TypeRef;
          expectedReferredType = expectedRef.referredType;
        }

        const valueType = this.inferType(
          expr.expr,
          scope,
          expectedReferredType
        );
        return {
          type: "TypeRef",
          referredType: valueType,
        };
      }

      case "Dereference": {
        const expectedRefType = {
          type: "TypeRef" as const,
          referredType: { type: "TypeNat" as const },
        };

        const savedExpectedType = expectedType;
        expectedType = expectedRefType;
        const refType = this.inferType(expr.expr, scope, expectedType);
        expectedType = savedExpectedType;

        if (refType.type !== "TypeRef") {
          throw this.error("ERROR_NOT_A_REFERENCE");
        }
        return refType.referredType;
      }

      case "Assignment": {
        const lhsType = this.inferType(expr.lhs, scope, expectedType);
        if (lhsType.type !== "TypeRef") {
          throw this.error("ERROR_NOT_A_REFERENCE");
        }

        const rhsType = this.inferType(expr.rhs, scope, expectedType);
        if (!this.checkTypeMatch(lhsType.referredType, rhsType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        return { type: "TypeUnit" };
      }

      case "ConstMemory": {
        if (!expectedType || expectedType.type !== "TypeRef") {
          throw this.error("ERROR_AMBIGUOUS_REFERENCE_TYPE");
        }
        return expectedType;
      }

      case "Panic": {
        // With #ambiguous-type-as-bottom, panic returns Bot
        return { type: "TypeBottom" };
      }

      case "Throw": {
        if (!scope.has("exception")) {
          throw this.error("ERROR_EXCEPTION_TYPE_NOT_DECLARED");
        }

        const exceptionType = scope.get("exception")!;
        const thrownType = this.inferType(expr.expr, scope, exceptionType);

        if (!this.isSubtype(thrownType, exceptionType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        // With #ambiguous-type-as-bottom, throw returns Bot
        return { type: "TypeBottom" };
      }

      case "TryCatch": {
        if (!scope.has("exception")) {
          throw this.error("ERROR_EXCEPTION_TYPE_NOT_DECLARED");
        }

        const tryType = this.inferType(expr.tryExpr, scope, expectedType);

        const catchScope = new Map(scope);
        if (expr.pattern.type === "PatternVar") {
          catchScope.set(expr.pattern.name, scope.get("exception")!);
        }

        const fallbackType = this.inferType(
          expr.fallbackExpr,
          catchScope,
          expectedType
        );

        if (!this.checkTypeMatch(tryType, fallbackType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        return tryType;
      }

      case "TryWith": {
        const tryType = this.inferType(expr.tryExpr, scope, expectedType);
        const fallbackType = this.inferType(
          expr.fallbackExpr,
          scope,
          expectedType
        );

        if (!this.checkTypeMatch(tryType, fallbackType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        return tryType;
      }

      case "Variant": {
        const variantType = this.inferType(expr.expr!, scope, expectedType);

        // Check if we have an expected variant type
        if (expectedType && expectedType.type === "TypeVariant") {
          const expectedVariant = expectedType as TypeVariant;
          const field = expectedVariant.fieldTypes.find(
            (f) => f.label === expr.label
          );

          if (!field) {
            throw this.error("ERROR_UNEXPECTED_VARIANT_LABEL");
          }

          if (field.fieldType && expr.expr) {
            this.requireType(expr.expr, field.fieldType, scope);
          }

          return expectedType;
        }

        // If no expected type, we can't infer the variant type
        throw this.error("ERROR_AMBIGUOUS_VARIANT_TYPE");
      }

      case "TypeCast": {
        const exprType = this.inferType(expr.expr, scope);

        // Check if the cast is valid using structural subtyping
        if (!this.isSubtype(exprType, expr.castType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        return expr.castType;
      }

      case "TryCastAs": {
        const tryType = this.inferType(expr.tryExpr, scope, expectedType);

        // Check if the cast is valid
        if (!this.isSubtype(tryType, expr.castType)) {
          // Cast failed, use fallback
          const fallbackType = this.inferType(
            expr.fallbackExpr,
            scope,
            expectedType
          );

          if (!this.checkTypeMatch(tryType, fallbackType)) {
            throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
          }

          return fallbackType;
        }

        // Cast succeeded, use success expression
        const successScope = new Map(scope);
        if (expr.pattern.type === "PatternVar") {
          successScope.set(expr.pattern.name, expr.castType);
        }

        const successType = this.inferType(
          expr.successExpr,
          successScope,
          expectedType
        );
        const fallbackType = this.inferType(
          expr.fallbackExpr,
          scope,
          expectedType
        );

        if (!this.checkTypeMatch(successType, fallbackType)) {
          throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
        }

        return successType;
      }

      default:
        throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
    }
  }

  private checkFunction(decl: DeclFun): void {
    if (decl.parameters.length !== 1) {
      throw this.error("ERROR_UNEXPECTED_TYPE_FOR_PARAMETER");
    }

    if (
      decl.returnType &&
      decl.returnType.type !== "TypeSum" &&
      this.containsInjection(decl.returnValue)
    ) {
      throw this.error("ERROR_UNEXPECTED_INJECTION");
    }

    const scope = new Map(this.symbolTable);
    scope.set(decl.parameters[0].name, decl.parameters[0].paramType);

    // Add nested function declarations to scope
    for (const nestedDecl of decl.nestedDeclarations) {
      if (nestedDecl.type === "DeclFun") {
        const type: Type = {
          type: "TypeFun",
          parametersTypes: nestedDecl.parameters.map((p) => p.paramType),
          returnType: nestedDecl.returnType || { type: "TypeUnit" },
        };
        scope.set(nestedDecl.name, type);
      }
    }

    const expectedType = decl.returnType || { type: "TypeUnit" };

    let adjustedType: Type;
    if (decl.returnType) {
      const actualType = this.inferType(decl.returnValue, scope, expectedType);
      if (
        actualType.type === "TypeList" &&
        decl.returnType.type !== "TypeList" &&
        decl.returnValue.type === "List"
      ) {
        throw this.error("ERROR_UNEXPECTED_LIST");
      }
      this.requireType(decl.returnValue, decl.returnType, scope);
      adjustedType = decl.returnType;
    } else {
      const actualType = this.inferType(decl.returnValue, scope, expectedType);
      adjustedType = actualType;
      if (actualType.type === "TypeList") {
        if (actualType.elementType.type === "TypeAuto") {
          // Handle ambiguous type as bottom
          adjustedType = {
            type: "TypeList",
            elementType: { type: "TypeBottom" },
          };
        }
      }
      if (adjustedType.type === "TypeSum") {
        if (
          adjustedType.left.type === "TypeAuto" ||
          adjustedType.right.type === "TypeAuto"
        ) {
          // Handle ambiguous type as bottom
          adjustedType = {
            type: "TypeSum",
            left:
              adjustedType.left.type === "TypeAuto"
                ? { type: "TypeBottom" }
                : adjustedType.left,
            right:
              adjustedType.right.type === "TypeAuto"
                ? { type: "TypeBottom" }
                : adjustedType.right,
          };
        }
      }
    }

    if (decl.returnType && !this.isSubtype(adjustedType, decl.returnType)) {
      throw this.error("ERROR_UNEXPECTED_TYPE_FOR_EXPRESSION");
    }

    // Check nested functions
    for (const nestedDecl of decl.nestedDeclarations) {
      if (nestedDecl.type === "DeclFun") {
        this.checkFunction(nestedDecl);
      }
    }
  }

  public check(program: Program): void {
    // First pass: collect exception types and variant declarations
    for (const decl of program.declarations) {
      if (decl.type === "DeclExceptionType") {
        this.symbolTable.set("exception", decl.exceptionType);
      }
      if (decl.type === "DeclExceptionVariant") {
        // Exception variants are available as exception types
        this.symbolTable.set(decl.name, decl.variantType);
      }
    }

    // Second pass: collect function declarations
    for (const decl of program.declarations) {
      if (decl.type === "DeclFun") {
        const type: Type = {
          type: "TypeFun",
          parametersTypes: decl.parameters.map((p) => p.paramType),
          returnType: decl.returnType || { type: "TypeUnit" },
        };
        this.symbolTable.set(decl.name, type);
      }
    }

    if (!this.symbolTable.has("main")) {
      throw this.error("ERROR_MISSING_MAIN");
    }

    // Third pass: type check all functions
    for (const decl of program.declarations) {
      if (decl.type === "DeclFun") {
        this.checkFunction(decl);
      }
    }
  }

  private containsInjection(expr: Expr): boolean {
    switch (expr.type) {
      case "Inl":
      case "Inr":
        return true;
      case "If":
        return (
          this.containsInjection(expr.thenExpr) ||
          this.containsInjection(expr.elseExpr)
        );
      case "Match":
        return expr.cases.some((c) => this.containsInjection(c.expr));
      case "Let":
        return this.containsInjection(expr.body);
      case "TypeAscription":
        return this.containsInjection(expr.expr);
      default:
        return false;
    }
  }
}

export function typecheckProgram(ast: Program): void {
  new TypeChecker().check(ast);
}
