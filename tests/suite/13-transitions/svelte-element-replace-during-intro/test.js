import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/dynamic-element-transition
export default defineTest({
	spec: ['transition.svelte-element.replace', 'transition.stop', 'transition.outro.global'],
	description: 'When the tag of a svelte:element changes during its intro, the old element is removed with its running intro and the new element plays no intro; the new element plays its outro later',
	kind: 'runtime',
	html: '<button>visible</button><button>h2</button>',

	test({ target, assert, flushSync, raf }) {
		const [visible, h2] = target.querySelectorAll('button');
		visible.click();
		flushSync();
		const h1 = /** @type {HTMLElement} */ (target.querySelector('h1'));
		raf.tick(0);
		assert.equal(h1.style.opacity, '0');
		raf.tick(50);
		h2.click();
		flushSync();
		const el = /** @type {HTMLElement} */ (target.querySelector('h2'));
		assert.equal(target.querySelector('h1'), null);
		assert.equal(h1.style.opacity, '');
		assert.equal(el.style.opacity, '');
		raf.tick(100);
		visible.click();
		flushSync();
		raf.tick(150);
		assert.equal(el.style.opacity, '0.5');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>visible</button><button>h2</button>');
	}
});
