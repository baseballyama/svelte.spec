import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.non-suspending'],
	description: 'await inside functions (script, event handler, $derived.by callback) and in the module script does not require experimental.async',
	kind: 'compile',
	compileOptions: { experimental: { async: false } },
	warnings: []
});
