import { defineTest } from '#harness';

/**
 * Checks every element rendered by main.svelte: the value of `data-v` must be the first code point
 * of the replacement that the host HTML parser (the reference for the named character reference
 * table of the HTML standard) gives `&` followed by the name. References whose replacement has two
 * code points are skipped: which code points the implementation uses for them is
 * implementation-defined (Annex E).
 * @param {ParentNode} root
 * @param {import('node:assert/strict')} assert
 */
function check(root, assert) {
	const oracle = document.createElement('div');
	const elements = root.querySelectorAll('i');
	assert.equal(elements.length, 2231);
	let checked = 0;
	for (const el of elements) {
		const name = /** @type {string} */ (el.getAttribute('data-n'));
		oracle.innerHTML = '&' + name;
		const expected = oracle.textContent ?? '';
		if ([...expected].length !== 1) continue;
		assert.equal(el.getAttribute('data-v'), expected, `&${name}`);
		checked += 1;
	}
	assert.ok(checked > 2000);
}

export default defineTest({
	spec: ['text.charref.named', 'text.charref.named-without-semicolon'],
	description: 'Every named character reference of the HTML standard decodes to its code point (in an attribute value with an expression chunk)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert }) => check(target, assert),
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		check(root, assert);
	}
});
