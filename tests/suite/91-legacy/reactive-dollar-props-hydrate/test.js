import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dollar-props'],
	description: 'Reactive statements referencing $$props or $$restProps run at initialization (also on the server) and again when any prop changes',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['props', '{"a":1,"b":"x"}'], ['rest', '{"a":1,"b":"x"}']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs.slice(2), [['props', '{"a":2,"b":"x"}'], ['rest', '{"a":2,"b":"x"}']]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [['props', '{"a":1,"b":"x"}'], ['rest', '{"a":1,"b":"x"}']]);
	}
});
