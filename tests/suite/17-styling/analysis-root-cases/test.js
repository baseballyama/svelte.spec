import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.root","css.analysis.has","css.unused.warning"],
	description: ":root is global-like, including with nested rules and :has(...) (ported from the reference test css/root)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
