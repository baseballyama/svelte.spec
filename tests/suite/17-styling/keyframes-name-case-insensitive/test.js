import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.unused-exempt', 'css.keyframes.vendor'],
	description: 'The name of a keyframes at-rule is recognized in any letter case: from and to are not analyzed as selectors',
	kind: 'compile',
	warnings: []
});
