import { defineTest } from '#harness';

const buttons = '<button>remove 2 and 3</button><button>remove all</button><button>reset</button><button>restore 2</button><button>restore 3</button>';

// ported from svelte/tests/runtime-runes/samples/transition-each-mixed-duration
export default defineTest({
	spec: ['transition.outro.each-group', 'transition.outro.each-group-resume', 'transition.outro.immediate'],
	description: 'Items of an outro group whose outro has finished wait for the group; an item selected again leaves the group, the other items stay while their outros run, and when no outro of the group is still running the other items are removed by that update',
	kind: 'runtime',
	html: buttons + '<p>1</p><p>2</p><p>3</p>',

	test({ target, assert, flushSync, raf }) {
		const [remove, removeAll, reset, restore, restorePending] = target.querySelectorAll('button');
		const step = (/** @type {HTMLElement} */ b) => {
			b.click();
			flushSync();
		};

		step(remove);
		raf.tick(200);
		// the zero-duration outro of 2 has finished, but 2 waits for 3
		assert.equal(target.querySelectorAll('p').length, 3);
		raf.tick(400);
		assert.htmlEqual(target.innerHTML, buttons + '<p>1</p>');

		step(reset);
		const restored = target.querySelectorAll('p')[1];
		step(removeAll);
		raf.tick(600);
		// 2 (finished) is selected again; 1 and 3 are still running
		step(restore);
		// 1 and 3 are still outroing, so they are not removed by this update
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent), ['1', '2', '3']);
		raf.tick(700);
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent), ['1', '2', '3']);
		raf.tick(800);
		assert.htmlEqual(target.innerHTML, buttons + '<p>2</p>');
		assert.equal(target.querySelector('p'), restored);

		// a group whose outros all finish immediately is removed at once
		step(removeAll);
		assert.htmlEqual(target.innerHTML, buttons);

		step(reset);
		const pending = target.querySelectorAll('p')[2];
		step(remove);
		raf.tick(1000);
		// selecting 3 again: 2, whose outro has finished, is removed by that update
		step(restorePending);
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent), ['1', '3']);
		assert.equal(target.querySelectorAll('p')[1], pending);

		step(removeAll);
		raf.tick(1400);
		assert.htmlEqual(target.innerHTML, buttons);
	}
});
