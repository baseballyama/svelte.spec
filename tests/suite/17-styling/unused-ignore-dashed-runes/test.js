import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.unused.ignore', 'markup.ignore.legacy-code', 'css.unused.warning'],
	description: "In runes mode the dashed legacy code css-unused-selector in the comment before the style element is reported once with legacy_code and suppresses nothing, so css_unused_selector is still emitted",
	kind: 'compile-warning',
	warnings: ['legacy_code', 'css_unused_selector']
});
