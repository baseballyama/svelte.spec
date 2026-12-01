import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.timing'],
	description: 'On an update, reactive statements run before the DOM is updated',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		assert.deepEqual(logs, []);
		flushSync();
		assert.deepEqual(logs, [['reactive', 1, '0']]);
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1</p>');
	}
});
