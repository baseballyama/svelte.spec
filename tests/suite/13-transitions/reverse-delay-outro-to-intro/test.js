import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.reverse.delay', 'transition.run.intro-initial-state', 'transition.reverse.outro-to-intro'],
	description: 'When an outro is reversed by an intro with a delay, the intro applies neither css(0, 1) nor tick(0, 1) during its delay, the outro keeps playing, and the intro then starts from the progress reached at the end of the delay',
	kind: 'runtime',
	html: '<button>toggle</button><p></p>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		toggle.click();
		flushSync();
		raf.tick(20);
		raf.tick(70);
		assert.equal(p.style.opacity, '0.5');

		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, []);
		assert.equal(p.style.opacity, '0.5');
		raf.tick(80);
		assert.equal(p.style.opacity, '0.4');
		raf.tick(89);
		assert.ok(!logs.includes('introstart'));
		assert.ok(!logs.includes('tick 0'));
		raf.tick(90);
		assert.equal(p.style.opacity, '0.3');
		// the intro from 0.3 lasts 70 ms
		raf.tick(115);
		assert.equal(p.style.opacity, '0.55');
		assert.ok(logs.includes('introstart'));
		raf.tick(200);
		assert.equal(p.style.opacity, '');
		assert.equal(logs.at(-1), 'tick 1');
	}
});
