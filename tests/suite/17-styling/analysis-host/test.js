import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.root","css.unused.warning"],
	description: ":host is global-like; the selectors after it are analyzed (ported from the reference test css/host)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
