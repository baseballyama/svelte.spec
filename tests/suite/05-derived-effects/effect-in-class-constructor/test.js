import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.class"],
	description: "An effect created in a class constructor during component initialization belongs to the component and is destroyed with it",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [inc, hide] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		hide.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['watch 0', 'teardown', 'watch 1', 'teardown']);
	}
});
