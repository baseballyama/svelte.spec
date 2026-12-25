import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.named-slot'],
	description: 'A let: directive on a svelte:element with a slot attribute receives the slot props of the named slot, in its content and its other directives',
	kind: 'runtime',
	html: '<button>+1</button><p slot="foo">0</p>',

	test({ assert, target, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>+1</button><p slot="foo">1</p>');
		target.querySelector('p').click();
		assert.deepEqual(logs, [1]);
	}
});
