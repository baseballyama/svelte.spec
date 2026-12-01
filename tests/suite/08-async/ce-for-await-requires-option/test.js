import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.required-tla'],
	description: 'A for await statement at the top level of the instance script suspends the script like a top-level await, so it requires experimental.async (proposed expected failure: the reference accepts it and generates invalid JavaScript)',
	kind: 'compile-error',
	compileOptions: { experimental: { async: false } },
	error: { code: 'experimental_async' }
});
