import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.direction', 'transition.outro.wait'],
	description: 'An out: directive plays no intro, and plays an outro that delays the removal of its element',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const [button] = target.querySelectorAll('button');

		button.click();
		flushSync();
		raf.tick(50);
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '');
		assert.deepEqual(logs, []);

		button.click();
		flushSync();
		assert.deepEqual(logs, ['shrink']);
		raf.tick(100);
		assert.equal(p.style.opacity, '0.5');
		raf.tick(150);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
