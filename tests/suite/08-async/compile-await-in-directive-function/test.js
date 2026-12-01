import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.illegal-directive'],
	description: 'await inside a function nested in a directive or attachment expression is not affected by illegal_await_expression',
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
