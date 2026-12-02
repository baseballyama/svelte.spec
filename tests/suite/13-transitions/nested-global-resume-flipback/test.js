import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-global-nested-resume-flipback (sveltejs/svelte#15604)
export default defineTest({
	spec: ['transition.outro.resume-removed', 'transition.outro.resume'],
	description: 'Content being removed whose condition becomes true again while an enclosing unit is also being removed is kept when that unit is selected again',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [toggle, fetch] = target.querySelectorAll('button');
		raf.tick(200);
		assert.ok(target.querySelector('.red'));
		toggle.click();
		flushSync();
		fetch.click();
		flushSync();
		raf.tick(230);
		toggle.click();
		flushSync();
		fetch.click();
		flushSync();
		raf.tick(2000);
		assert.ok(target.querySelector('.red'));
	}
});
