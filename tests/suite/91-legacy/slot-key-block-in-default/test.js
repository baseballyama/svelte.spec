import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.content-scope'],
	description: 'A key block in default slot content re-creates its content when the parent state it depends on changes (ported from runtime-legacy/key-block-component-slot)',
	kind: 'runtime',
	html: '<button>Reset!</button>',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['mount']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['mount', 'unmount', 'mount']);
	}
});
