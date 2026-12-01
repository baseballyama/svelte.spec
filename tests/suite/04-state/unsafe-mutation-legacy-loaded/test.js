import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.derived", "state.unsafe-mutation.mode"],
	description: "state_unsafe_mutation depends only on the mode of the component, also when a legacy-mode component is loaded and the runes component has no component context (proposed expected failure of the reference implementation; client only)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
