import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.error-code', 'conformance.diag.runtime-error'],
	description: 'A runtime error carries its code in production mode (server rendering does not detect this condition, so only client and hydrate modes run)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'state_unsafe_mutation'
});
