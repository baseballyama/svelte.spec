import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "An identifier is a valid pseudo-class argument",
	kind: 'compile',
	warnings: []
});
