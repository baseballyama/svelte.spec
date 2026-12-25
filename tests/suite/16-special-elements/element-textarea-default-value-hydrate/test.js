import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.hydrate', 'attr.runtime.default-value-plain'],
	description: 'Hydrating a textarea rendered by svelte:element with a defaultValue attribute claims the server-rendered element and applies the default value',
	kind: 'runtime',
	modes: ['hydrate'],

	test({ target, assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, [true]);
		const textarea = target.querySelector('textarea');
		assert.equal(textarea.defaultValue, 'hello');
		assert.equal(textarea.value, 'hello');
	}
});
