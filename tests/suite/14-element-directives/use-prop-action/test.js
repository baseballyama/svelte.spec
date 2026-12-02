import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.name.scope', 'use.update'],
	description: 'An action name may refer to a prop; a parameter that reads a prop calls update when the prop changes',
	kind: 'runtime',
	html: '<button>change</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['called', 'DIV', 'foo'], ['update', 'bar']]);
	}
});
