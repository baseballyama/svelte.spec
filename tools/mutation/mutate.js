/**
 * Mutant generation and coverage instrumentation for the mutation testing of the conformance
 * suite (see run.js and spec/96-annex-g-test-quality).
 *
 * Both work on the source text of one module of the `svelte` package, parsed with acorn. A mutant
 * is a single text replacement `{ start, end, replacement }` derived from one AST node by one
 * operator of the standard set below. Coverage probes are calls `__mcov(n)` inserted before every
 * statement, at the entry of every function, and around expression bodies of arrow functions and
 * class field initializers; every mutant records the innermost probe whose execution is necessary
 * for the mutated code to run (`probe`), so that only the tests that execute that probe need to
 * run against it.
 */
import { Parser } from 'acorn';

/** @typedef {import('acorn').Node & Record<string, any>} AnyNode */

/**
 * @typedef {object} Mutant
 * @property {string} file path relative to the package root
 * @property {number} start
 * @property {number} end
 * @property {string} replacement
 * @property {string} operator
 * @property {string} original source text of [start, end)
 * @property {number} line 1-based
 * @property {number} column 0-based
 * @property {number} probe index of the covering probe, local to the file
 * @property {boolean} static true when the code runs when the module is evaluated (outside any function)
 */

const SKIPPED_FILES = [
	// generated message plumbing: the text is implementation-defined, and which codes the suite
	// exercises is checked by tools/check-diagnostics.js
	/(^|\/)errors\.js$/,
	/(^|\/)warnings\.js$/
];

/** @param {string} file */
export function isSkippedFile(file) {
	return SKIPPED_FILES.some((re) => re.test(file));
}

/** @param {string} source */
export function parse(source) {
	return Parser.parse(source, { ecmaVersion: 'latest', sourceType: 'module', locations: true });
}

const BINARY_SWAPS = /** @type {Record<string, [string, string][]>} */ ({
	__proto__: null,
	'<': [['<=', 'ConditionalBoundary']],
	'<=': [['<', 'ConditionalBoundary']],
	'>': [['>=', 'ConditionalBoundary']],
	'>=': [['>', 'ConditionalBoundary']],
	'===': [['!==', 'EqualityOperator']],
	'!==': [['===', 'EqualityOperator']],
	'==': [['!=', 'EqualityOperator']],
	'!=': [['==', 'EqualityOperator']],
	'+': [['-', 'ArithmeticOperator']],
	'-': [['+', 'ArithmeticOperator']],
	'*': [['/', 'ArithmeticOperator']],
	'/': [['*', 'ArithmeticOperator']],
	'%': [['*', 'ArithmeticOperator']],
	'&': [['|', 'BitwiseOperator']],
	'|': [['&', 'BitwiseOperator']],
	'^': [['&', 'BitwiseOperator']],
	'<<': [['>>', 'BitwiseOperator']],
	'>>': [['<<', 'BitwiseOperator']],
	'>>>': [['<<', 'BitwiseOperator']],
	'&&': [['||', 'LogicalOperator']],
	'||': [['&&', 'LogicalOperator']],
	'??': [['&&', 'LogicalOperator']]
});

const ASSIGNMENT_SWAPS = /** @type {Record<string, string>} */ ({
	__proto__: null,
	'+=': '-=',
	'-=': '+=',
	'*=': '/=',
	'/=': '*=',
	'|=': '&=',
	'&=': '|=',
	'^=': '&=',
	'<<=': '>>=',
	'>>=': '<<=',
	'&&=': '||=',
	'||=': '&&=',
	'??=': '&&='
});

const METHOD_SWAPS = /** @type {Record<string, string>} */ ({
	__proto__: null,
	some: 'every',
	every: 'some',
	startsWith: 'endsWith',
	endsWith: 'startsWith',
	toUpperCase: 'toLowerCase',
	toLowerCase: 'toUpperCase',
	indexOf: 'lastIndexOf',
	lastIndexOf: 'indexOf',
	min: 'max',
	max: 'min',
	trimStart: 'trimEnd',
	trimEnd: 'trimStart',
	find: 'findLast',
	findLast: 'find',
	shift: 'pop',
	pop: 'shift',
	unshift: 'push',
	push: 'unshift'
});

const STATEMENT_LIST_KEYS = new Set(['body', 'consequent']);

/** @param {AnyNode} node */
function isFunction(node) {
	return (
		node.type === 'FunctionDeclaration' ||
		node.type === 'FunctionExpression' ||
		node.type === 'ArrowFunctionExpression'
	);
}

/**
 * Calls of the generated diagnostics helpers (`e.code(...)`, `w.code(...)`): their arguments only
 * feed the message text and the reported location, which are implementation-defined.
 * @param {AnyNode} node
 */
function isDiagnosticCall(node) {
	return (
		node.type === 'CallExpression' &&
		node.callee.type === 'MemberExpression' &&
		!node.callee.computed &&
		node.callee.object.type === 'Identifier' &&
		(node.callee.object.name === 'e' || node.callee.object.name === 'w')
	);
}

/** @param {AnyNode} node */
function isUndefined(node) {
	return (
		(node.type === 'Identifier' && node.name === 'undefined') ||
		(node.type === 'UnaryExpression' && node.operator === 'void')
	);
}

/** @param {AnyNode} stmt */
function isExit(stmt) {
	if (stmt.type === 'ReturnStatement' || stmt.type === 'ContinueStatement') return true;
	if (stmt.type === 'BlockStatement') {
		const last = stmt.body[stmt.body.length - 1];
		return !!last && (last.type === 'ReturnStatement' || last.type === 'ContinueStatement');
	}
	return false;
}

/**
 * Walks a module, assigns probes and collects mutants.
 * @param {string} file path relative to the package root
 * @param {string} source
 * @returns {{ mutants: Mutant[], probes: Array<{ kind: 'before' | 'entry' | 'wrap', pos: number, end?: number, static: boolean, fn: number }> }}
 */
export function analyze(file, source) {
	const ast = /** @type {AnyNode} */ (parse(source));
	/** @type {Array<{ kind: 'before' | 'entry' | 'wrap', pos: number, end?: number, static: boolean, fn: number }>} */
	const probes = [];
	/** @type {Mutant[]} */
	const mutants = [];
	const skipped = isSkippedFile(file);

	/** @type {number[]} */
	const probe_stack = [];
	let fn_depth = 0;
	/** entry probes of the enclosing functions */
	/** @type {number[]} */
	const fn_stack = [];
	let diag_depth = 0;

	/**
	 * @param {'before' | 'entry' | 'wrap'} kind
	 * @param {number} pos
	 * @param {number} [end]
	 */
	const new_probe = (kind, pos, end) => {
		const index = probes.length;
		const fn = kind === 'before' ? (fn_stack.length ? fn_stack[fn_stack.length - 1] : -1) : index;
		probes.push({ kind, pos, end, static: fn_depth === 0, fn });
		if (kind !== 'before') fn_stack.push(index);
		return index;
	};

	/**
	 * @param {AnyNode} node
	 * @param {string} operator
	 * @param {number} start
	 * @param {number} end
	 * @param {string} replacement
	 */
	const add = (node, operator, start, end, replacement) => {
		if (skipped || diag_depth > 0) return;
		const original = source.slice(start, end);
		if (original === replacement) return;
		mutants.push({
			file,
			start,
			end,
			replacement,
			operator,
			original,
			line: node.loc.start.line,
			column: node.loc.start.column,
			probe: probe_stack.length ? probe_stack[probe_stack.length - 1] : -1,
			static: fn_depth === 0
		});
	};

	/** @param {AnyNode} n */
	const text = (n) => source.slice(n.start, n.end);

	/**
	 * Mutants of one node (the node itself, not its children).
	 * @param {AnyNode} node
	 * @param {AnyNode | null} parent
	 * @param {string | null} key
	 */
	const mutate = (node, parent, key) => {
		switch (node.type) {
			case 'IfStatement': {
				add(node.test, 'ConditionalNegation', node.test.start, node.test.end, `!(${text(node.test)})`);
				add(node.test, 'ConditionalTrue', node.test.start, node.test.end, 'true');
				add(node.test, 'ConditionalFalse', node.test.start, node.test.end, 'false');
				if (node.alternate && node.alternate.type !== 'IfStatement') {
					add(
						node,
						'SwapBranches',
						node.consequent.start,
						node.alternate.end,
						`{ ${text(node.alternate)} } else { ${text(node.consequent)} }`
					);
				}
				if (!node.alternate && isExit(node.consequent)) {
					add(node, 'RemoveEarlyExit', node.start, node.end, ';');
				}
				break;
			}
			case 'ConditionalExpression': {
				add(node.test, 'ConditionalNegation', node.test.start, node.test.end, `!(${text(node.test)})`);
				add(node.test, 'ConditionalTrue', node.test.start, node.test.end, 'true');
				add(node.test, 'ConditionalFalse', node.test.start, node.test.end, 'false');
				// the operands may be parenthesized: swap the full text between `?`, `:` and the end
				const q = node.test.end + locate_operator(source.slice(node.test.end, node.consequent.start), '?');
				const c = node.consequent.end + locate_operator(source.slice(node.consequent.end, node.alternate.start), ':');
				if (q >= node.test.end && c >= node.consequent.end) {
					add(node, 'SwapBranches', q + 1, node.end, ` ${source.slice(c + 1, node.end).trim()} : ${source.slice(q + 1, c).trim()}`);
				}
				break;
			}
			case 'WhileStatement':
			case 'DoWhileStatement':
			case 'ForStatement': {
				if (node.test) {
					add(node.test, 'ConditionalNegation', node.test.start, node.test.end, `!(${text(node.test)})`);
					add(node.test, 'ConditionalFalse', node.test.start, node.test.end, 'false');
				}
				break;
			}
			case 'BinaryExpression':
			case 'LogicalExpression': {
				const swaps = BINARY_SWAPS[node.operator];
				if (swaps) {
					// the operator token lies between the operands
					const offset = locate_operator(source.slice(node.left.end, node.right.start), node.operator);
					const op_start = node.left.end + offset;
					if (offset !== -1) {
						for (const [replacement, operator] of swaps) {
							add(node, operator, op_start, op_start + node.operator.length, replacement);
						}
					}
				}
				break;
			}
			case 'AssignmentExpression': {
				const swap = ASSIGNMENT_SWAPS[node.operator];
				if (swap) {
					const offset = locate_operator(source.slice(node.left.end, node.right.start), node.operator);
					if (offset !== -1) {
						const op_start = node.left.end + offset;
						add(node, 'AssignmentOperator', op_start, op_start + node.operator.length, swap);
					}
				}
				break;
			}
			case 'UpdateExpression': {
				const op = node.operator;
				const op_start = node.prefix ? node.start : node.argument.end + locate_operator(source.slice(node.argument.end, node.end), op);
				add(node, 'UpdateOperator', op_start, op_start + 2, op === '++' ? '--' : '++');
				break;
			}
			case 'UnaryExpression': {
				if (node.operator === '!' || node.operator === '~' || node.operator === '-' || node.operator === '+') {
					add(node, 'UnaryOperator', node.start, node.start + 1, '');
				}
				break;
			}
			case 'Literal': {
				if (parent && (parent.type === 'ImportDeclaration' || parent.type === 'ExportNamedDeclaration' || parent.type === 'ExportAllDeclaration' || parent.type === 'ImportExpression')) break;
				if (parent && (parent.type === 'Property' || parent.type === 'PropertyDefinition' || parent.type === 'MethodDefinition') && key === 'key' && !parent.computed) break;
				if (typeof node.value === 'boolean') {
					add(node, 'BooleanLiteral', node.start, node.end, String(!node.value));
				} else if (typeof node.value === 'number' && Number.isInteger(node.value) && !/^0[xob]/i.test(node.raw)) {
					const v = node.value;
					add(node, 'ConstantReplacement', node.start, node.end, v === 0 ? '1' : v === 1 ? '0' : String(v + 1));
				} else if (typeof node.value === 'string') {
					add(node, 'StringLiteral', node.start, node.end, node.value === '' ? '"__mutant__"' : "''");
				}
				break;
			}
			case 'TemplateLiteral': {
				if (parent?.type === 'TaggedTemplateExpression') break;
				if (node.expressions.length === 0) {
					add(node, 'StringLiteral', node.start, node.end, node.quasis[0].value.raw === '' ? '"__mutant__"' : "''");
				}
				break;
			}
			case 'ExpressionStatement': {
				if (node.directive) break;
				const e = node.expression;
				if (
					e.type === 'CallExpression' ||
					e.type === 'AssignmentExpression' ||
					e.type === 'UpdateExpression' ||
					e.type === 'AwaitExpression' ||
					e.type === 'ChainExpression' ||
					e.type === 'NewExpression'
				) {
					add(node, e.type === 'AssignmentExpression' || e.type === 'UpdateExpression' ? 'RemoveAssignment' : 'RemoveCall', node.start, node.end, ';');
				}
				break;
			}
			case 'ThrowStatement': {
				add(node, 'RemoveThrow', node.start, node.end, ';');
				break;
			}
			case 'ReturnStatement': {
				if (node.argument && !isUndefined(node.argument) && node.argument.type !== 'Literal') {
					add(node.argument, 'ReturnValue', node.argument.start, node.argument.end, 'undefined');
				}
				break;
			}
			case 'MemberExpression': {
				if (node.optional) {
					const between = source.slice(node.object.end, node.property.start);
					const q = between.indexOf('?.');
					if (q !== -1) add(node, 'OptionalChaining', node.object.end + q, node.object.end + q + 2, node.computed ? '' : '.');
				}
				if (!node.computed && node.property.type === 'Identifier' && METHOD_SWAPS[node.property.name] && parent?.type === 'CallExpression' && key === 'callee') {
					add(node.property, 'MethodExpression', node.property.start, node.property.end, METHOD_SWAPS[node.property.name]);
				}
				break;
			}
			case 'CallExpression': {
				if (node.optional) {
					const between = source.slice(node.callee.end, node.end);
					const q = between.indexOf('?.');
					if (q !== -1) add(node, 'OptionalChaining', node.callee.end + q, node.callee.end + q + 2, '');
				}
				break;
			}
			case 'ArrayExpression': {
				if (node.elements.length > 0) add(node, 'ArrayDeclaration', node.start, node.end, '[]');
				break;
			}
		}
	};

	/**
	 * @param {AnyNode} node
	 * @param {AnyNode | null} parent
	 * @param {string | null} key
	 */
	const visit = (node, parent, key) => {
		if (!node || typeof node.type !== 'string') return;
		if (node.type === 'ImportDeclaration' || node.type === 'ExportAllDeclaration') return;
		if (node.type === 'ExportNamedDeclaration' && node.source) return;

		const is_diag = isDiagnosticCall(node);
		if (is_diag) {
			// the call itself can be removed (RemoveCall on its statement), its arguments are not mutated
			mutate(node, parent, key);
			diag_depth++;
			for (const arg of node.arguments) visit(arg, node, 'arguments');
			diag_depth--;
			return;
		}

		let pushed = 0;
		if (isFunction(node)) {
			fn_depth++;
			if (node.body.type === 'BlockStatement') {
				probe_stack.push(new_probe('entry', node.body.start + 1));
			} else {
				probe_stack.push(new_probe('wrap', node.body.start, node.body.end));
			}
			pushed++;
		} else if (node.type === 'PropertyDefinition' && node.value && !node.static) {
			// evaluated when an instance is constructed
			fn_depth++;
			mutate(node, parent, key);
			if (node.computed) visit(node.key, node, 'key');
			probe_stack.push(new_probe('wrap', node.value.start, node.value.end));
			visit(node.value, node, 'value');
			probe_stack.pop();
			fn_stack.pop();
			fn_depth--;
			return;
		}

		mutate(node, parent, key);

		for (const k of Object.keys(node)) {
			if (k === 'loc' || k === 'start' || k === 'end' || k === 'type') continue;
			const value = node[k];
			if (Array.isArray(value)) {
				const is_list = STATEMENT_LIST_KEYS.has(k) && (node.type === 'Program' || node.type === 'BlockStatement' || node.type === 'SwitchCase' || node.type === 'StaticBlock');
				for (const child of value) {
					if (!child) continue;
					if (is_list && typeof child.type === 'string' && child.type !== 'ImportDeclaration' && child.type !== 'ExportAllDeclaration' && !(child.type === 'ExportNamedDeclaration' && child.source)) {
						probe_stack.push(new_probe('before', child.start));
						visit(child, node, k);
						probe_stack.pop();
					} else {
						visit(child, node, k);
					}
				}
			} else if (value && typeof value === 'object' && typeof value.type === 'string') {
				visit(value, node, k);
			}
		}

		while (pushed--) {
			probe_stack.pop();
			fn_stack.pop();
			fn_depth--;
		}
	};

	visit(ast, null, null);
	return { mutants, probes };
}

/**
 * Finds the operator token in the text between two operands, skipping comments and parentheses.
 * @param {string} between
 * @param {string} op
 */
function locate_operator(between, op) {
	let i = 0;
	while (i < between.length) {
		const c = between[i];
		if (c === '/' && between[i + 1] === '*') {
			i = between.indexOf('*/', i + 2) + 2;
			continue;
		}
		if (c === '/' && between[i + 1] === '/') {
			i = between.indexOf('\n', i);
			if (i === -1) return -1;
			continue;
		}
		if (between.startsWith(op, i)) return i;
		i++;
	}
	return -1;
}

/**
 * Returns the source of the module with coverage probes inserted. Probe `i` of the file is
 * global probe `offset + i`.
 * @param {string} source
 * @param {ReturnType<typeof analyze>['probes']} probes
 * @param {number} offset
 * @param {number} total total number of probes of all files
 */
export function instrument(source, probes, offset, total) {
	/** @type {Array<{ pos: number, text: string, order: number }>} */
	const edits = [];
	probes.forEach((p, i) => {
		const id = offset + i;
		if (p.kind === 'before' || p.kind === 'entry') {
			edits.push({ pos: p.pos, text: `__mcov(${id});`, order: 1 });
		} else {
			edits.push({ pos: p.pos, text: `(__mcov(${id}), `, order: 0 });
			edits.push({ pos: /** @type {number} */ (p.end), text: `)`, order: 2 });
		}
	});
	// apply from the end; at equal positions closing parens go after earlier insertions
	edits.sort((a, b) => b.pos - a.pos || b.order - a.order);
	let out = source;
	for (const e of edits) out = out.slice(0, e.pos) + e.text + out.slice(e.pos);
	return (
		out +
		`\nfunction __mcov(i) { (globalThis.__svelte_mutation_coverage ??= new Uint8Array(${total}))[i] = 1; }\n`
	);
}

/**
 * Applies a mutant to the source of its file.
 * @param {string} source
 * @param {Pick<Mutant, 'start' | 'end' | 'replacement'>} m
 */
export function apply(source, m) {
	return source.slice(0, m.start) + m.replacement + source.slice(m.end);
}
