import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-abort
export default defineTest({
	spec: ['transition.reverse.outro-to-intro', 'transition.intro.global', 'transition.outro.global'],
	description: 'Global transitions of an unkeyed each block inside an if branch (or an else branch) reverse when the branch is selected again during its outro, while items added by the same update play their intros from 0',
	kind: 'runtime',
	ssrHtml: '<button>hide</button><button>show</button><div>a</div><div>a</div>',

	test({ target, assert, flushSync, raf }) {
		raf.tick(100);
		const [hide, show] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		raf.tick(125);
		const opacities = () => [...target.querySelectorAll('div')].map((d) => /** @type {HTMLElement} */ (d).style.opacity);
		assert.deepEqual(opacities(), ['0.75', '0.75']);
		show.click();
		flushSync();
		raf.tick(150);
		assert.deepEqual([...target.querySelectorAll('div')].map((d) => d.textContent), ['a', 'b', 'c', 'a', 'b', 'c']);
		assert.deepEqual(opacities(), ['', '0.25', '0.25', '', '0.25', '0.25']);
		raf.tick(175);
		assert.deepEqual(opacities(), ['', '0.5', '0.5', '', '0.5', '0.5']);
	}
});
