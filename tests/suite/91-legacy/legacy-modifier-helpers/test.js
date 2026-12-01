import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.modifiers'],
	description: 'The modifier functions of svelte/legacy wrap a handler with the behavior of the corresponding on: modifier',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs }) {
		target.querySelector('a').click();
		assert.deepEqual(logs, [['pd', true]]);
		logs.length = 0;
		const b = target.querySelector('b');
		b.click();
		b.click();
		assert.deepEqual(logs, [['once', false], 'outer', 'outer']);
		logs.length = 0;
		target.querySelector('span').click();
		assert.deepEqual(logs, ['outer']);
		logs.length = 0;
		target.querySelector('i').click();
		assert.deepEqual(logs, [['self', false], 'outer']);
		logs.length = 0;
		target.querySelector('u').click();
		assert.deepEqual(logs, ['outer']);
		logs.length = 0;
		target.querySelector('s').click();
		assert.deepEqual(logs, [['sip', false]]);
	}
});
