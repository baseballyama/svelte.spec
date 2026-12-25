import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.intro-initial-state', 'transition.outro.each-group'],
	description: 'An intro that replaces an outro which has already finished (its item waits for its outro group) makes no initial tick call during its delay; the styles of the finished outro stay until the intro starts',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs }) {
		const [remove, restore] = target.querySelectorAll('button');
		const p = /** @type {HTMLElement} */ (target.querySelector('#p2'));
		remove.click();
		flushSync();
		raf.tick(50);
		raf.tick(60);
		assert.equal(logs.at(-1), '0 1');
		assert.equal(p.style.opacity, '0');
		raf.tick(100);
		logs.length = 0;

		restore.click();
		flushSync();
		assert.equal(target.querySelector('#p2'), p);
		raf.tick(149);
		assert.deepEqual(logs, []);
		assert.equal(p.style.opacity, '0');
		raf.tick(150);
		raf.tick(155);
		assert.equal(logs.at(-1), '0.5 0.5');
		raf.tick(160);
		assert.equal(logs.at(-1), '1 0');
		assert.equal(p.style.opacity, '');
	}
});
