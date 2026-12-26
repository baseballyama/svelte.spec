import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.stop'],
	description: 'When content is destroyed while a reversal waits to replace another waiting reversal, the run that still plays is aborted too',
	kind: 'runtime',
	isolate: true, // a run that is not aborted would tick in later tests
	html: '<button>outer</button><button>inner</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [outer, inner] = target.querySelectorAll('button');
		const click = (/** @type {HTMLElement} */ button) => {
			button.click();
			flushSync();
		};
		click(inner);
		raf.tick(100);
		raf.tick(200);
		click(inner); // the outro waits until 300
		raf.tick(210);
		click(inner); // the second intro waits until 310
		raf.tick(220);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0.12');

		click(outer);
		assert.equal(target.querySelector('p'), null);
		assert.equal(p.style.opacity, '');

		logs.length = 0;
		for (const time of [230, 300, 310, 400, 1100, 1200, 2000]) raf.tick(time);
		assert.deepEqual(logs, []);
	}
});
