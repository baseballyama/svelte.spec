import { defineTest } from '#harness';

const expected = '\u2242\u0338|fj|<\u20D2|=\u20E5';

export default defineTest({
	spec: ['text.charref.named'],
	description: 'A named character reference whose replacement has two code points decodes to both, in text and in attribute values',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert }) => {
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.textContent, expected);
		assert.equal(p.getAttribute('data-a'), expected);
	},
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		const p = /** @type {HTMLElement} */ (root.querySelector('p'));
		assert.equal(p.textContent, expected);
		assert.equal(p.getAttribute('data-a'), expected);
	}
});
