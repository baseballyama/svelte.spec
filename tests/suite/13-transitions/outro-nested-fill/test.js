import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-css-deferred-removal
export default defineTest({
	spec: ['transition.run.fill', 'transition.outro.wait', 'transition.outro.local'],
	description: 'The outros of an element and of its descendant both play; the finished descendant keeps its final styles until the longer outro of its ancestor ends and the unit is removed',
	kind: 'runtime',
	html: '<button>hide</button><span class="outer"><span class="inner">double transition</span></span>',

	test({ target, assert, flushSync, raf }) {
		target.querySelector('button')?.click();
		flushSync();
		raf.tick(150);
		const outer = /** @type {HTMLElement} */ (target.querySelector('.outer'));
		const inner = /** @type {HTMLElement} */ (target.querySelector('.inner'));
		assert.equal(outer.style.opacity, '0.25');
		assert.equal(inner.style.left, '0px');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>hide</button>');
	}
});
