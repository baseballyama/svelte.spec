import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.derived"],
	description: "Assigning a raw state variable inside a derived throws state_unsafe_mutation as for $state (client only)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
