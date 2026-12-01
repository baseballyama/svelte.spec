import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.lenient-declaration"],
	description: "A declaration without a colon is accepted",
	kind: 'compile',
	warnings: []
});
