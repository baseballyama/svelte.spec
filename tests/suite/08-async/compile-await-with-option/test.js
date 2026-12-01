import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.option', 'async.suspending.positions'],
	description: 'With experimental.async, await is accepted at the top level of the instance script, in $derived and in template expressions',
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
