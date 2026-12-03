import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.glitch-free', 'reactivity.inv.glitch-free', 'reactivity.inv.memoization'],
	description: 'Reactions never observe a mix of old and new values: a diamond of deriveds is evaluated once per change and the effect runs once with consistent values',
	kind: 'runtime',
	html: '<button>inc</button><p>true</p>',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['sum', '1 2 3 5', 'sum', '2 4 6 10']);
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>true</p>');
	}
});
