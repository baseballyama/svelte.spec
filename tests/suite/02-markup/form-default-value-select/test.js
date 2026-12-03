import { defineTest } from '#harness';

/** @param {HTMLSelectElement} s */
const sel = (s) => [...s.options].map((o) => o.selected);

/** @param {HTMLSelectElement} s @param {number[]} indexes */
function choose(s, indexes) {
	for (let i = 0; i < s.options.length; i++) s.options[i].selected = indexes.includes(i);
	s.dispatchEvent(new Event('change', { bubbles: true }));
}

export default defineTest({
	spec: ['html.select.default-value', 'attr.runtime.static-name-exact'],
	description: 'defaultValue of select elements in a form: initial selection; a form reset restores the default after a user change; a changed default applies at the next reset but does not move the current selection; a default option added later; a static lowercase defaultvalue attribute of a select is applied as defaultValue (not set as a content attribute); a static defaultValue after a spread wins; a multiple default (array) and its removal (undefined)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: async ({ target, assert, flushSync }) => {
		const s = target.querySelectorAll('select');
		const reset = /** @type {HTMLInputElement} */ (target.querySelector('input[type=reset]'));
		/** @param {string} name */
		const button = (name) => /** @type {HTMLButtonElement} */ (target.querySelector(`.${name}`));

		assert.deepEqual(sel(s[0]), [false, true, false]);
		assert.deepEqual(sel(s[1]), [true]);
		assert.deepEqual(sel(s[2]), [false, true]);
		assert.equal(s[2].hasAttribute('defaultvalue'), false);
		assert.deepEqual(sel(s[3]), [true, false]);
		assert.deepEqual(sel(s[4]), [true, false, true]);

		choose(s[0], [2]);
		choose(s[4], [1]);
		flushSync();
		reset.click();
		await Promise.resolve();
		flushSync();
		assert.deepEqual(sel(s[0]), [false, true, false]);
		assert.deepEqual(sel(s[4]), [true, false, true]);

		choose(s[0], [2]);
		button('update').click();
		flushSync();
		assert.deepEqual(sel(s[0]), [false, false, true]);
		assert.deepEqual([...s[0].options].map((o) => o.defaultSelected), [true, false, false]);

		button('add').click();
		flushSync();
		await Promise.resolve();
		assert.deepEqual(sel(s[1]), [false, true]);
		assert.equal(s[1].options[1].defaultSelected, true);

		reset.click();
		await Promise.resolve();
		flushSync();
		assert.deepEqual(sel(s[0]), [true, false, false]);

		choose(s[4], [1]);
		button('clear').click();
		flushSync();
		assert.equal([...s[4].options].some((o) => o.defaultSelected), false);
		reset.click();
		await Promise.resolve();
		flushSync();
		assert.deepEqual(sel(s[4]), [false, false, false]);
	}
});
