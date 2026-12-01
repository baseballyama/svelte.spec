import { defineTest } from '#harness';

export default defineTest({
spec: ["source.style.end-tag-gt"],
	description: "The > of the style end tag may be omitted at the end of the source text",
	kind: 'compile',
	warnings: []
});
