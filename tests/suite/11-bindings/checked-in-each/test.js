import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.checked.initial', 'bind.checked.change-event', 'bind.runtime.member'],
	description: 'bind:checked on members of each items reads and assigns the item of its own iteration (from the Svelte test binding-input-checkbox-deep-contextual)',
	kind: 'runtime',
	ssrHtml: '<input type="checkbox" /><input type="checkbox" checked /><button>add</button><output>b</output>',

	test({ target, assert, flushSync }) {
		const [add] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const boxes = () => [...target.querySelectorAll('input')];
		assert.deepEqual(boxes().map((b) => b.checked), [false, true]);
		boxes()[0].click();
		flushSync();
		assert.equal(output.textContent, 'a,b');
		boxes()[1].click();
		flushSync();
		assert.equal(output.textContent, 'a');
		add.click();
		flushSync();
		assert.deepEqual(boxes().map((b) => b.checked), [true, false, true]);
		boxes()[2].click();
		flushSync();
		assert.equal(output.textContent, 'a');
	}
});
