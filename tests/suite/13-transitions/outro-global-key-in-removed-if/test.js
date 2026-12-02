import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-if-nested-access-property
export default defineTest({
	spec: ['transition.outro.global', 'transition.outro.wait'],
	description: 'A global outro inside a key block plays when an enclosing if branch is removed; the branch, which is inert meanwhile, does not re-evaluate expressions that would now throw',
	kind: 'runtime',
	html: '<button>clear</button><p>keyed</p><p>sibling</p>',

	test({ target, assert, flushSync, raf }) {
		// let the intro played by mount (client mode) finish
		raf.tick(100);
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clear</button><p>keyed</p><p>sibling</p>');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>clear</button>');
	}
});
