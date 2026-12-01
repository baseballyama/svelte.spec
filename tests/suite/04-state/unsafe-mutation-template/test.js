import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.template"],
	description: "Assigning state while evaluating an if condition throws state_unsafe_mutation (client only: the server does not track reactions)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
