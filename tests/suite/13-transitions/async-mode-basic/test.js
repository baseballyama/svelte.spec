import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.css', 'transition.reverse.outro-to-intro', 'transition.outro.wait'],
	description: 'With the experimental.async option, intros, outros and reversals behave as without it',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		raf.tick(100);
		assert.deepEqual(logs, ['introend']);
		btn.click();
		flushSync();
		raf.tick(150);
		assert.equal(p.style.opacity, '0.5');
		btn.click();
		flushSync();
		assert.equal(target.querySelector('p'), p);
		raf.tick(200);
		assert.equal(p.style.opacity, '');
		assert.deepEqual(logs, ['introend', 'introend']);
		btn.click();
		flushSync();
		raf.tick(300);
		assert.equal(target.querySelector('p'), null);
		assert.deepEqual(logs, ['introend', 'introend', 'outroend']);
	}
});
