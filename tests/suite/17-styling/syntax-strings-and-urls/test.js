import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.strings-and-urls"],
	description: "Semicolons and braces inside strings and url() do not end a value",
	kind: 'compile',
	warnings: []
});
