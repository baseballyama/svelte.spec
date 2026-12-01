import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.inert'],
	description: 'An element is inert while its outro runs, and its inert property is restored when it is selected again',
	kind: 'runtime',
	html: '<button>toggle</button><p></p><span></span>',

	test({ target, assert, flushSync, raf }) {
		const [toggle] = target.querySelectorAll('button');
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
		raf.tick(200);
	}
});
