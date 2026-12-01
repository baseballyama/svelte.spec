import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.inout.restart', 'transition.outro.resume'],
	description: 'When an element with in: and out: is selected again during its outro, the outro is aborted and reset with tick(1, 0), and the intro starts from progress 0',
	kind: 'runtime',
	html: '<button>toggle</button><p></p>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		toggle.click();
		flushSync();
		raf.tick(40);
		assert.equal(p.style.opacity, '0.6');

		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['out 1 0']);
		assert.equal(target.querySelector('p'), p);
		assert.equal(p.style.opacity, '0');
		raf.tick(65);
		assert.equal(p.style.opacity, '0.25');
		raf.tick(140);
		assert.equal(p.style.opacity, '');
		assert.deepEqual(logs, ['out 1 0']);
	}
});
