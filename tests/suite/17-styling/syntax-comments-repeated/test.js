import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept"],
	description: "Consecutive comments at the top level (ported from the reference test css/comment-repeated)",
	kind: 'compile',
	warnings: []
});
