import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.root","css.unused.global"],
	description: ":root, :host and view-transition pseudo-elements are global-like and never reported",
	kind: 'compile',
	warnings: []
});
