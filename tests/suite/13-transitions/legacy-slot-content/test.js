import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-slot
export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local', 'transition.reverse.intro-to-outro'],
	description: 'In legacy mode, an element passed as slot content is directly in the if branch of the child component that renders the slot: its local transition plays and reverses',
	kind: 'runtime',
	html: '<button>toggle</button><div></div>',

	test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		raf.tick(0);
		assert.equal(p.dataset.t, '0');
		raf.tick(50);
		assert.equal(p.dataset.t, '0.5');
		btn.click();
		flushSync();
		raf.tick(75);
		assert.equal(p.dataset.t, '0.25');
		raf.tick(100);
		assert.equal(p.dataset.t, '0');
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div></div>');
	}
});
