import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.syntax","use.modifiers"],
	description: "use: directives without value, with an expression value, with a quoted single expression, with white space around =, with a dotted name and with modifiers are accepted",
	kind: 'compile',
	warnings: []
});
