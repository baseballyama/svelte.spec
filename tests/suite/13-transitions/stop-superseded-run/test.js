import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.stop'],
	description: 'When content is destroyed after waiting reversals have started one after the other and while another one waits, no run goes on',
	kind: 'runtime',
	isolate: true, // a run that is not aborted would tick in later tests
	html: '<button>outer</button><button>inner</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [outer, inner] = target.querySelectorAll('button');
		const click = (/** @type {HTMLElement} */ button) => {
			button.click();
			flushSync();
		};
		click(inner); // the first intro plays from 100 to 1100
		raf.tick(100);
		raf.tick(200);
		click(inner);
		raf.tick(210);
		click(inner); // the first outro is due at 300, the second intro at 310
		raf.tick(310);
		raf.tick(320);
		click(inner); // the second outro waits until 420, the second intro plays
		raf.tick(330);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));

		click(outer);
		assert.equal(target.querySelector('p'), null);
		assert.equal(p.style.opacity, '');

		logs.length = 0;
		for (const time of [340, 420, 430, 1000, 1100, 1200, 2000]) raf.tick(time);
		assert.deepEqual(logs, []);
	}
});
