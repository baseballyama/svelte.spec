import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-static-subtree
export default defineTest({
	spec: ['transition.outro.local', 'transition.outro.wait', 'transition.intro.local'],
	description: 'A local transition on a descendant element (not a top-level node) of a branch is directly in the branch: its outro plays and delays the removal of the whole branch, and its intro plays when the branch is added again',
	kind: 'runtime',
	html: '<button>toggle</button><div><span>123</span></div>',

	test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		raf.tick(250);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><span style="opacity: 0.5;">123</span></div>');
		raf.tick(500);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><span style="opacity: 0;">123</span></div>');
		raf.tick(1000);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><span>123</span></div>');
	}
});
