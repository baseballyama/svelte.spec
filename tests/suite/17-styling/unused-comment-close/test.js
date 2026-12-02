import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.list-entry","css.syntax.strings-and-urls","css.unused.warning"],
	description: "*/ inside attribute selector values and strings does not end a comment (ported from the reference test css/unused-comment-close)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
