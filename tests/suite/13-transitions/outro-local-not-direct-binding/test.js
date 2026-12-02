import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-if-outro-unrelated-component-binding-update and -store-update
export default defineTest({
	spec: ['transition.outro.local', 'transition.outro.immediate'],
	description: 'In legacy mode, when a binding update removes the if branch of the parent, the local outro of an inner if block of the child does not play and the content is removed at once',
	kind: 'runtime',
	html: '<button>hide</button><button>bool</button><div></div>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '');
		assert.deepEqual(logs, []);
	}
});
