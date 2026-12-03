import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.global.selector-list'],
	description: ':global(*.a) after another simple selector is rejected: its first simple selector is the universal selector',
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector_list' }
});
