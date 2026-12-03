import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore', 'markup.ignore.legacy-list'],
	description: "In legacy mode the dashed legacy code css-unused-selector in the comment before the style element also ignores its replacement css_unused_selector, so no warning is emitted",
	kind: 'compile',
	warnings: []
});
