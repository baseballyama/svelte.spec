import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.customizable-select.rich'],
	description: 'On a host whose HTML parser drops elements inside option (jsdom), an option with rich dynamic content is rendered with its elements, and the nodes after the select are hydrated and updated (hydration continues after the rich content)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const [option, plain] = target.querySelectorAll('option');
		const p = /** @type {HTMLParagraphElement} */ (target.querySelector('p'));
		assert.equal(option.textContent, 'hello hello');
		assert.equal(option.querySelector('span')?.textContent, 'hello');
		assert.equal(plain.textContent, 'Plain text');
		assert.equal(p.textContent, 'hello');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(option.textContent, 'changed changed');
		assert.equal(p.textContent, 'changed');
		assert.equal(target.querySelectorAll('option').length, 2);
	}
});
