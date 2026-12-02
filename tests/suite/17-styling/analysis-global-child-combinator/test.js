import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant","css.global.fn"],
	description: "A child combinator from a global relative selector matches an element whose element parent may be global (ported from the reference test css/global-with-child-combinator)",
	kind: 'compile',
	warnings: []
});
