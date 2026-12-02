import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.logical-assignment"],
	description: "A logical assignment to a state field that short-circuits performs no write, so it does not throw state_unsafe_mutation inside a derived (port of runtime-runes/class-private-fields-logical-assignment, plus a public field)",
	kind: 'runtime',
	html: '<p>truthy||value|public</p>'
});
