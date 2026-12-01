import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-assignment"],
	description: "Assigning this['x'] before the declaration this.x = $state(...)",
	kind: 'compile-error',
	error: { code: 'state_field_invalid_assignment' }
});
