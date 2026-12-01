import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.static-same-name"],
	description: "A static field may have the same name as an instance state field (expected failure: the reference rejects it with state_field_invalid_assignment)",
	kind: 'compile',
	warnings: []
});
