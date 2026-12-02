import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.mutation'],
	description: 'Update and compound assignment expressions on a member of legacy state invalidate it; other bindings are not invalidated',
	kind: 'runtime',
	html: '<button>inc</button><button>add</button><p>0</p>',
	test({ target, assert, flushSync, logs }) {
		const [inc, add] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
		add.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');
		assert.deepEqual(logs, [['other', 'x']]);
	}
});
