import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-if-else-block-intro (and transition-js-intro-enabled-by-option)
export default defineTest({
	spec: ['transition.intro.global', 'transition.intro.local', 'transition.intro.mount-option', 'transition.intro.hydrate-option', 'transition.outro.in-only'],
	description: 'A global intro in the initial branch plays on mount but not on hydrate by default; switching branches removes the in:-only branch at once and plays the local intro of the new branch',
	kind: 'runtime',
	ssrHtml: '<button>x</button><div id="no">no</div>',

	test({ target, assert, flushSync, raf, mode }) {
		const no = /** @type {HTMLElement} */ (target.querySelector('#no'));
		raf.tick(0);
		assert.equal(no.dataset.t, mode === 'client' ? '0' : undefined);
		raf.tick(200);
		assert.equal(no.dataset.t, mode === 'client' ? '0.5' : undefined);
		raf.tick(500);
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(target.querySelector('#no'), null);
		const yes = /** @type {HTMLElement} */ (target.querySelector('#yes'));
		assert.equal(yes.dataset.t, '0');
		raf.tick(700);
		assert.equal(yes.dataset.t, '0.5');
		raf.tick(900);
	}
});
