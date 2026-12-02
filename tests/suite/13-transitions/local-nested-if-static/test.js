import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-if-nested-static
export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local', 'transition.outro.immediate'],
	description: 'A local transition in an inner if block whose condition never changes plays neither when the outer block adds nor when it removes the content',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div>text</div>');
		btn.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
		assert.deepEqual(logs, []);
	}
});
