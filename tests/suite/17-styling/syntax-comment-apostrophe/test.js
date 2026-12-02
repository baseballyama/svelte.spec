import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "An apostrophe inside a comment in a value does not open a string (ported from the reference test css/comment-with-apostrophe)",
	kind: 'compile',
	warnings: []
});
