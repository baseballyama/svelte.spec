import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.root","css.unused.global"],
	description: "View-transition pseudo-elements are global-like and never unused (ported from the reference test css/view-transition)",
	kind: 'compile',
	warnings: []
});
