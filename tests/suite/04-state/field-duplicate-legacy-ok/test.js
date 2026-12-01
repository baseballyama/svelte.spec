import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member-plain"],
	description: "Duplicate class members are not checked in legacy mode",
	kind: 'compile',
	warnings: []
});
