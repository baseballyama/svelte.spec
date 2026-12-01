import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.illegal-directive'],
	description: 'Near miss: an await in the body of a getter or setter of a function binding written as a function expression (not an arrow function) does not raise illegal_await_expression',
	kind: 'compile',
	compileOptions: { experimental: { async: true } }
});
