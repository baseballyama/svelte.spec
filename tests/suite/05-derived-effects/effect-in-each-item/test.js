import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.nested.destroy"],
	description: "Effects created inside an each block item are destroyed when the item is removed",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['teardown 2']);
	}
});
