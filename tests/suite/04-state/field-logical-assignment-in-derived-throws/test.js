import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.logical-assignment", "state.unsafe-mutation.derived"],
	description: "A logical assignment to a state field that does not short-circuit writes the field, so inside a derived it throws state_unsafe_mutation (client only: the server does not track reactions)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
