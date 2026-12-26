import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.stop'],
	description: 'When content is destroyed after three reversals during the delay, every run that still plays is aborted',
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
		for (const time of [210, 220, 230]) {
			click(inner);
			raf.tick(time);
		}
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		click(outer);
		assert.equal(target.querySelector('p'), null);
		assert.equal(p.style.opacity, '');

		logs.length = 0;
		for (const time of [240, 310, 320, 330, 400, 1100, 1200, 2000]) raf.tick(time);
		assert.deepEqual(logs, []);
	}
});
