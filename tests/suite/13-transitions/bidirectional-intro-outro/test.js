import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.direction', 'transition.outro.wait', 'transition.run.css', 'transition.intro.local'],
	description: 'A transition: directive plays an intro when its branch is added and an outro that keeps the whole branch in the DOM until it finishes',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');

		button.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(p.style.opacity, '0');

		raf.tick(50);
		assert.equal(p.style.opacity, '0.5');

		raf.tick(100);
		assert.equal(p.style.opacity, '');

		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p style="opacity: 1;">hello</p><span>no transition</span>');

		raf.tick(175);
		assert.equal(p.style.opacity, '0.25');
		assert.ok(target.querySelector('span'), 'elements without transitions wait for the outro');

		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
