import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.cdo-cdc"],
	description: "<!-- and --> around a comment at the top level (ported from the reference test css/comment-html)",
	kind: 'compile',
	warnings: []
});
