import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-aborted-outro-in-each
export default defineTest({
	spec: ['transition.inout.restart', 'transition.outro.resume', 'transition.run.delay'],
	description: 'Items of an unkeyed each block selected again during their delayed outros keep their DOM nodes; each aborted outro calls tick(1, 0), whether or not its delay had elapsed',
	kind: 'runtime',
	html: '<button>clear</button><button>restore</button><span>one</span><span>two</span><span>three</span>',

	test({ target, assert, flushSync, raf }) {
		const [clear, restore] = target.querySelectorAll('button');
		const spans = /** @type {NodeListOf<HTMLElement>} */ (target.querySelectorAll('span'));
		clear.click();
		flushSync();
		raf.tick(25);
		assert.equal(spans[0].dataset.t, '0.75');
		assert.equal(spans[1].dataset.t, undefined);
		assert.equal(spans[2].dataset.t, undefined);
		raf.tick(50);
		raf.tick(100);
		raf.tick(125);
		assert.equal(spans[0].dataset.t, '0');
		assert.equal(spans[1].dataset.t, '0.25');
		assert.equal(spans[2].dataset.t, '0.75');

		restore.click();
		flushSync();
		raf.tick(225);
				assert.deepEqual([...target.querySelectorAll('span')], [...spans]);
		assert.deepEqual([...spans].map((s) => s.dataset.t), ['1', '1', '1']);
	}
});
