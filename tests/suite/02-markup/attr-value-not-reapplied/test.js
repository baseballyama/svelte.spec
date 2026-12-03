import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.update', 'attr.spread.update'],
	description: 'Updating another attribute of the element does not re-apply a value or checked attribute whose value is unchanged, so the user-edited value and checkedness are kept',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const [text, check, text2, check2] = target.querySelectorAll('input');
		const textarea = /** @type {HTMLTextAreaElement} */ (target.querySelector('textarea'));
		text.value = 'typed';
		textarea.value = 'typed';
		check.checked = true;
		text2.value = 'typed';
		check2.checked = true;
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(text.getAttribute('data-count'), '1');
		assert.equal(text2.getAttribute('data-count'), '1');
		assert.deepEqual([text.value, textarea.value, check.checked, text2.value, check2.checked], ['typed', 'typed', true, 'typed', true]);
	}
});
