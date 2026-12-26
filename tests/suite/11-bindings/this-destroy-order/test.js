import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.destroy-timing'],
	description: 'When several bind:this directives assign null in the teardown of one effect, the one whose effect is destroyed last assigns first',
	kind: 'runtime',

	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['c', 'null'], ['b', 'null'], ['a', 'null']]);
	}
});
