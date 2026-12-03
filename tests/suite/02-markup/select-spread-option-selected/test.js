import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.static', 'attr.spread.merge'],
	description: 'A static selected attribute of an option selects it when the select has a spread attribute (and no value)',
	kind: 'runtime',
	test: ({ target, assert }) => {
		const select = /** @type {HTMLSelectElement} */ (target.querySelector('select'));
		assert.equal(select.selectedIndex, 1);
		assert.equal(select.getAttribute('aria-label'), 'l');
	}
});
