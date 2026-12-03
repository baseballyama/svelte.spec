import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.global.selector-list'],
	description: ':global(*) after another simple selector is rejected: the universal selector counts as a type selector',
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector_list' }
});
