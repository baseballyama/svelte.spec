import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.tla.for-await', 'source.tla.instance-experimental', 'mode.for-await'],
	description: 'for await at the top level of the instance script of a component with no runes option and no rune is rejected without experimental.async',
	kind: 'compile-error',
	error: { code: 'experimental_async' }
});
