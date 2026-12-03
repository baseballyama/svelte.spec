import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.default-value'],
	description: 'defaultValue of a textarea with non-empty content sets the defaultValue property while the value stays the content, initially and after the default changes, on the client and after hydration',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const textarea = /** @type {HTMLTextAreaElement} */ (target.querySelector('textarea'));
		assert.equal(textarea.value, 'content');
		assert.equal(textarea.defaultValue, 'x');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(textarea.value, 'content');
		assert.equal(textarea.defaultValue, 'y');
	}
});
