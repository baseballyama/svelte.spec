import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.global-prefix","css.keyframes.unused-exempt"],
	description: "A -global- keyframes at-rule in a component without elements (ported from the reference test css/global-keyframes-with-no-elements)",
	kind: 'compile',
	warnings: []
});
