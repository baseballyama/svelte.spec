import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.non-suspending'],
	description: 'await inside functions and in the module script is accepted with experimental.async as well',
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
