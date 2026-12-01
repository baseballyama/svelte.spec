import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.direction', 'transition.outro.in-only', 'transition.outro.immediate'],
	description: 'An in: directive plays an intro, and does not delay the removal of its element',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');

		button.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		raf.tick(25);
		assert.equal(p.style.opacity, '0.25');

		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
