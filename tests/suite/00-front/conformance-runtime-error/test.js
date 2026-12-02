import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.error'],
	description: 'Where a runtime error is required, an error is thrown (language level); its code is checked only from the diagnostic level on (server rendering does not detect this condition, so only client and hydrate modes run)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	runtimeError: 'state_unsafe_mutation'
});
