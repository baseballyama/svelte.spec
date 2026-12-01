import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.stop', 'transition.outro.local'],
	description: 'When content is destroyed without playing its local outro, its running intro is aborted: no further ticks or events',
	kind: 'runtime',
	html: '<button>outer</button><button>inner</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [outer, inner] = target.querySelectorAll('button');
		inner.click();
		flushSync();
		raf.tick(50);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0.5');

		outer.click();
		flushSync();
		assert.equal(target.querySelector('p'), null);
		assert.equal(p.style.opacity, '');

		logs.length = 0;
		raf.tick(75);
		raf.tick(200);
		assert.deepEqual(logs, []);
	}
});
