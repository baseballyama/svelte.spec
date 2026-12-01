import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.style.end-tag-gt"],
	description: "The > of the style end tag may be omitted before other text; the text after </style is template content",
	kind: "runtime",
	html: "<p>a</p>x",
});
