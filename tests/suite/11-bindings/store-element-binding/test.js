import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.store'],
	description: 'A binding of an element to $store, or to a member of $store, sets the store (from the Svelte tests binding-store and binding-store-deep)',
	kind: 'runtime',
	compileOptions: { runes: true },
	ssrHtml: '<input value="a" /><input value="x" /><button>log</button><output>a x y</output>',

	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		a.value = 'b';
		a.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, 'b x y');
		button.click();
		b.value = 'z';
		b.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		button.click();
		assert.equal(output.textContent, 'b z y');
		assert.equal(logs[1], logs[0] + 1);
	}
});
