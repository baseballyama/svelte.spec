import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-global-nested-resume-each (sveltejs/svelte#15604)
export default defineTest({
	spec: ['transition.outro.resume-removed', 'transition.outro.nested-global-resume'],
	description: 'An each item whose removal started earlier is not selected again when the enclosing branch is removed and selected again; the other items are kept',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [remove, fetch] = target.querySelectorAll('button');
		raf.tick(200);
		assert.equal(target.querySelectorAll('.item').length, 3);
		remove.click();
		flushSync();
		fetch.click();
		flushSync();
		raf.tick(230);
		fetch.click();
		flushSync();
		raf.tick(2000);
		assert.deepEqual([...target.querySelectorAll('.item')].map((el) => el.textContent), ['a', 'c']);
	}
});
