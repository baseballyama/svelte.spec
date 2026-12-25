import { defineTest } from '#harness';

const expected = '\u{30EDD}|\u{40000}|\u{E0080}|\u{F0001}|\u{10FFFD}|\u{F0001}';

export default defineTest({
	spec: ['text.charref.hex', 'text.charref.decimal'],
	description: 'Numeric references to code points above U+2FFFF (the tertiary ideographic plane, unassigned planes, and the supplementary private use planes) decode to their code point, in text and in attribute values',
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
