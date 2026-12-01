import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.anywhere"],
	description: "$state.eager is accepted in templates, attributes and initializers",
	kind: 'compile'
});
