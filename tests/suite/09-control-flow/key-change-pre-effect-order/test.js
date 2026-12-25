import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.change'],
	description: 'When the key changes, an $effect.pre of the new content runs before the teardown functions of the old content, and an $effect of the new content runs after them',
	kind: 'runtime',
	html: '<button>next</button><p>1</p>',

	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>next</button><p>2</p>');
		assert.deepEqual(logs, ['pre 2', 'pre teardown 1', 'effect teardown 1', 'effect 2']);
	}
});
