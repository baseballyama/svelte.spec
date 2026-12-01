import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attr.case-sensitive"],
	description: "An attribute whose name starts with ON is not an event attribute and is not subject to its early error",
	kind: 'compile',
	warnings: []
});
