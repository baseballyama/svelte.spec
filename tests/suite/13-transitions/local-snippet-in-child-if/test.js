import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-snippet
export default defineTest({
	spec: ['transition.intro.local', 'transition.reverse.intro-to-outro'],
	description: 'Content of a snippet rendered by a render tag in an if branch of another component is directly in that branch: its local transition plays when the branch changes, and reverses',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		raf.tick(50);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p style="opacity: 0.5;">hello</p>');
		button.click();
		flushSync();
		raf.tick(75);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p style="opacity: 0.25;">hello</p>');
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
