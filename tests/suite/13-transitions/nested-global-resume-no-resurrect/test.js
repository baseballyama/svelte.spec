import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-global-nested-resume (sveltejs/svelte#15604)
export default defineTest({
	spec: ['transition.outro.resume-removed', 'transition.outro.nested-global-resume'],
	description: 'Content whose own removal started earlier is not selected again when an enclosing unit, removed afterwards, is selected again',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [hide, fetch] = target.querySelectorAll('button');
		raf.tick(200);
		assert.ok(target.querySelector('.red'));
		hide.click();
		flushSync();
		fetch.click();
		flushSync();
		raf.tick(250);
		fetch.click();
		flushSync();
		raf.tick(2000);
		assert.equal(target.querySelector('.red'), null);
		assert.ok(target.querySelector('div'));
	}
});
