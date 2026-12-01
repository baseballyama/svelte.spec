import { defineTest } from '#harness';

export default defineTest({
	spec: ["class.syntax","class.modifiers"],
	description: "class: directives with expression values, quoted single expressions, white space around =, shorthand and modifiers are accepted",
	kind: 'compile',
	warnings: []
});
