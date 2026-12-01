import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.sequence"],
	description: "A parenthesized sequence expression in an attach tag on a component is allowed",
	kind: 'compile',
	warnings: []
});
