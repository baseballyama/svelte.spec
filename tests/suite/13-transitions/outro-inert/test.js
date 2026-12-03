import { defineTest } from '#harness';
import { uninstallInert } from './inert.js';

export default defineTest({
	spec: ['transition.outro.inert'],
	description: 'An element is inert while its outro runs, and its inert property is restored to its value at creation (not its current value) when it is selected again',
	kind: 'runtime',
	html: '<button>toggle</button><button>flag</button><p></p><span></span><b></b>',

	testServer() {
		uninstallInert();
	},

	test({ target, assert, flushSync, raf }) {
		try {
			const [toggle, flag] = target.querySelectorAll('button');
			const b = /** @type {HTMLElement} */ (target.querySelector('b'));
			// the inert property of b changes after b is created; it is restored to its creation-time value
			flag.click();
			flushSync();
			assert.equal(b.inert, true);
			assert.ok(b.hasAttribute('inert'), 'the inert property reflects the content attribute');
			const p = /** @type {HTMLElement} */ (target.querySelector('p'));
			const span = /** @type {HTMLElement} */ (target.querySelector('span'));
			const initial = p.inert;
			assert.ok(!initial);

			toggle.click();
			flushSync();
			assert.equal(p.inert, true);
			assert.ok(!span.inert, 'an in: directive does not make its element inert');

			raf.tick(50);
			toggle.click();
			flushSync();
			assert.equal(p.inert, initial);
			assert.equal(b.inert, false);
			raf.tick(200);
		} finally {
			uninstallInert();
		}
	}
});
