import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.before-update', 'legacy.lifecycle.after-update'],
	description: 'When hydrating, beforeUpdate runs during hydration (the server-rendered DOM is present) and afterUpdate after it; on update they see the DOM before and after the change',
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['before', 0, '0'], ['after', 0, '0']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs.slice(2), [['before', 1, '0'], ['after', 1, '1']]);
	}
});
