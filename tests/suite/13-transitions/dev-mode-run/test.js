import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.css', 'transition.run.tick', 'transition.reverse.intro-to-outro', 'transition.events.deactivated'],
	description: 'In development mode, transitions run and reverse as in production mode and emit no runtime warning',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>toggle</button>',
	runtimeWarnings: [],

	test({ target, assert, flushSync, raf, logs }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		raf.tick(40);
		assert.equal(p.style.opacity, '0.4');
		btn.click();
		flushSync();
		raf.tick(60);
		assert.equal(p.style.opacity, '0.2');
		raf.tick(80);
		assert.equal(target.querySelector('p'), null);
		assert.ok(!logs.includes('introend'));
		assert.deepEqual(logs.slice(-2), ['tick 0', 'outroend']);
	}
});
