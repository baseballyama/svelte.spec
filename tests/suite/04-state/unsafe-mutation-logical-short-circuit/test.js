import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.logical-assignment"],
	description: "A logical assignment to a state variable performs Set even when it short-circuits, so flag ||= false with a truthy flag inside a derived throws state_unsafe_mutation (client only)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
