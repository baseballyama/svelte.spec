import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.syntax"],
	description: "style: directives with expression, text, unquoted, mixed and shorthand values, white space around =, the important modifier and custom properties are accepted",
	kind: 'compile',
	warnings: []
});
