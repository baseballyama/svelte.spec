import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.proxy"],
	description: "Assigning a property of an outer state proxy inside a derived throws state_unsafe_mutation (client only)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
