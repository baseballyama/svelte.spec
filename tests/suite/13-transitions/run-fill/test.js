import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.fill'],
	description: 'When an intro finishes its styles are removed; the final styles of an outro stay applied until the element is removed',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		raf.tick(99);
		assert.notEqual(p.style.opacity, '');
		raf.tick(100);
		assert.equal(p.style.opacity, '');

		toggle.click();
		flushSync();
		raf.tick(200);
		assert.deepEqual(logs, ['outroend 0 true']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
