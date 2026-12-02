import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/component-transition
export default defineTest({
	spec: ['transition.svelte-element.toggle', 'transition.reverse.outro-to-intro', 'transition.reverse.intro-to-outro'],
	description: 'Toggling the tag of a svelte:element between a name and null several times in one task keeps at most one element, which is removed after its outro when the tag ends up null',
	kind: 'runtime',
	ssrHtml: '<button>toggle</button><section><div>CONTENT</div></section>',

	test({ target, assert, flushSync, raf }) {
		raf.tick(500);
		const [button] = target.querySelectorAll('button');
		const section = /** @type {HTMLElement} */ (target.querySelector('section'));
		for (let i = 0; i < 7; i++) button.click();
		raf.tick(500);
		assert.equal(section.children.length, 1);
		flushSync();
		raf.tick(1001);
		assert.equal(section.children.length, 0);
	}
});
