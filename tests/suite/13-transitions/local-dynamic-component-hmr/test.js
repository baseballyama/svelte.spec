import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/component-transition-hmr
export default defineTest({
	spec: ['transition.intro.local.transparent'],
	description: 'In development mode with hmr, a local intro at the top level of a dynamic component plays when the component changes back to it',
	kind: 'runtime',
	compileOptions: { dev: true, hmr: true },
	runtimeWarnings: { client: [], hydrate: [] },

	test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		raf.tick(500);
		btn.click();
		flushSync();
		assert.equal(target.querySelector('.red'), null);
		btn.click();
		flushSync();
		raf.tick(750);
		const div = /** @type {HTMLElement} */ (target.querySelector('.red'));
		assert.equal(div.style.opacity, '0.5');
		raf.tick(1000);
	}
});
