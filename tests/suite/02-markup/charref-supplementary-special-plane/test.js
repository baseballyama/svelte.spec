import { defineTest } from '#harness';

const expected = '\u{E0001}|\u{E007F}|\u{E0100}|\u{E01EF}|\u{10000}|\u{2FFFF}';

export default defineTest({
	spec: ['text.charref.hex'],
	description: 'Numeric references to the supplementary planes accepted by ValidateCharacterReference (planes 1 and 2, U+E0000-U+E007F and U+E0100-U+E01EF) decode to their code point, in text and in attribute values',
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
