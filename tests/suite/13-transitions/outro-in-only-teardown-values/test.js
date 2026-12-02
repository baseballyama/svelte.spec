import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-intro-teardown-context
export default defineTest({
	spec: ['transition.outro.in-only', 'transition.outro.immediate'],
	description: 'Content whose only transition is an in: directive is destroyed during the flush that removes it, like content without transitions (its teardowns see the same values)',
	kind: 'runtime',
	html: '<button>hide</button><div><p>child</p></div><p>child</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual(logs, ['show true', 'show true']);
		assert.htmlEqual(target.innerHTML, '<button>hide</button>');
	}
});
