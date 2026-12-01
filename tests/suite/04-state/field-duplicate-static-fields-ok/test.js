import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member-static-fields"],
	description: "Near miss: two static fields with the same name are accepted",
	kind: 'compile',
	warnings: []
});
