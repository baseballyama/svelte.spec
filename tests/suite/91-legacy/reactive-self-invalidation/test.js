import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.self-invalidation'],
	description: 'A reactive statement that assigns one of its own dependencies is not run again in the same flush',
	kind: 'runtime',
	html: '<button>inc</button><p>0</p>',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['clamp', 5]]);
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>2</p>');
	}
});
