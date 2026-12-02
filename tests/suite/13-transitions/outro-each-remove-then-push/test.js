import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-each and transition-each-2
export default defineTest({
	spec: ['transition.outro.wait', 'transition.outro.each-group'],
	description: 'An each item whose outro is running keeps playing it, and stays in the document, when a later update adds items to the block',
	kind: 'runtime',
	html: '<button>push</button><button>shift</button><button>clear</button><ul></ul>',

	test({ target, assert, flushSync, raf }) {
		const [push, shift, clear] = target.querySelectorAll('button');
		const texts = () => [...target.querySelectorAll('li')].map((li) => li.textContent).sort();
		push.click();
		push.click();
		push.click();
		flushSync();
		assert.deepEqual(texts(), ['0', '1', '2']);

		shift.click();
		flushSync();
		raf.tick(50);
		const li = /** @type {HTMLElement} */ (target.querySelector('li'));
		assert.equal(li.dataset.t, '0.5');
		push.click();
		flushSync();
		assert.equal(li.dataset.t, '0.5');
		assert.deepEqual(texts(), ['0', '1', '2', '3']);
		raf.tick(100);
		assert.deepEqual(texts(), ['1', '2', '3']);

		clear.click();
		flushSync();
		raf.tick(150);
		push.click();
		flushSync();
		assert.deepEqual(texts(), ['1', '2', '3', '4']);
		raf.tick(175);
		assert.equal(/** @type {HTMLElement} */ ([...target.querySelectorAll('li')].find((l) => l.textContent === '1')).dataset.t, '0.25');
		raf.tick(200);
		assert.deepEqual(texts(), ['4']);
	}
});
