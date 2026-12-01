import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.value-progress'],
	description: 'A `value` of 0 on a progress element, as an attribute or from a spread, makes it determinate',
	kind: 'runtime',
	ssrHtml: '<progress value="0"></progress><progress value="0"></progress>',
	test: ({ target, assert }) => {
		for (const p of target.querySelectorAll('progress')) {
			assert.equal(p.hasAttribute('value'), true);
			assert.equal(p.value, 0);
			assert.equal(p.matches(':indeterminate'), false);
		}
	}
});
