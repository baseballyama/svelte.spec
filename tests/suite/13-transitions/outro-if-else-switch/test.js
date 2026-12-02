import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-if-else-block-outro, -elseif-block-outro, -dynamic-outro and -not-dynamic-outro
export default defineTest({
	spec: ['transition.outro.local', 'transition.outro.wait', 'transition.outro.resume', 'transition.inout.restart'],
	description: 'Switching between the branches of an if/else if/else block plays the out: outro of the old branch only (the new branch has no intro); switching back during the outro keeps the old element and aborts its outro',
	kind: 'runtime',
	html: '<button>x</button><button>y</button><div id="maybe">maybe</div>',

	test({ target, assert, flushSync, raf }) {
		const [x, y] = target.querySelectorAll('button');
		const maybe = /** @type {HTMLElement} */ (target.querySelector('#maybe'));
		x.click();
		flushSync();
		const yes = /** @type {HTMLElement} */ (target.querySelector('#yes'));
		raf.tick(25);
		assert.equal(maybe.dataset.t, '0.75');
		assert.equal(yes.dataset.t, undefined);

		x.click();
		flushSync();
		assert.equal(target.querySelector('#maybe'), maybe);
		assert.equal(maybe.dataset.t, '1');
		raf.tick(50);
		assert.equal(yes.dataset.t, '0.75');
		raf.tick(125);
		assert.deepEqual([...target.querySelectorAll('div')].map((d) => d.id), ['maybe']);

		y.click();
		flushSync();
		raf.tick(175);
		assert.equal(maybe.dataset.t, '0.5');
		assert.deepEqual([...target.querySelectorAll('div')].map((d) => d.id).sort(), ['maybe', 'no']);
		raf.tick(225);
		assert.deepEqual([...target.querySelectorAll('div')].map((d) => d.id), ['no']);
	}
});
