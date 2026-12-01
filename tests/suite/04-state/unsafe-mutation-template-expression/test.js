import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.template"],
	description: "Assigning state while evaluating an expression tag that calls a function throws state_unsafe_mutation (client only)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
