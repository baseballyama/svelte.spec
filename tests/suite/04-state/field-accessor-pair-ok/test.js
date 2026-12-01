import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member-accessor-pair"],
	description: "A getter/setter pair and a static and an instance method with the same name are accepted",
	kind: 'compile',
	warnings: []
});
