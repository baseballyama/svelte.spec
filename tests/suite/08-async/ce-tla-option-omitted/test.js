import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-tla', 'async.enable.option'],
	description: 'A top-level await is rejected when the experimental option is omitted entirely (the option defaults to false)',
	kind: 'compile-error',
	compileOptions: {},
	error: { code: 'experimental_async' }
});
