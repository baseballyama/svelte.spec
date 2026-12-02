import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-component
export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local'],
	description: 'Local transitions at the top level of a component rendered directly in an if branch (with a plain or a member-expression tag) play when the branch is added and removed',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p style="opacity: 0;">foo</p><p style="opacity: 0;">foo</p>');
		raf.tick(50);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p style="opacity: 0.5;">foo</p><p style="opacity: 0.5;">foo</p>');
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>foo</p><p>foo</p>');
		btn.click();
		flushSync();
		raf.tick(150);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p style="opacity: 0.5;">foo</p><p style="opacity: 0.5;">foo</p>');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
