import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.delay', 'transition.run.intro-initial-state'],
	description: 'During the delay of an outro the outro applies no styles; it starts when the delay has elapsed',
	kind: 'runtime',
	html: '<button>toggle</button><p></p>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		toggle.click();
		flushSync();
		assert.equal(p.style.opacity, '');

		raf.tick(49);
		assert.equal(p.style.opacity, '');
		assert.deepEqual(logs, []);

		raf.tick(50);
		assert.deepEqual(logs, ['outrostart']);
		raf.tick(100);
		assert.equal(p.style.opacity, '0.5');
		raf.tick(150);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
