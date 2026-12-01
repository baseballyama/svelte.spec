import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.warning.quoted"],
	description: "No warning in legacy mode",
	kind: "compile",
	warnings: []
});
