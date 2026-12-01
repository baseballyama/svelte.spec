import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.eager"],
	description: "Writing outer state while the argument of $state.eager is evaluated throws state_unsafe_mutation (client only: the server does not track reactions)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
