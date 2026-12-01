import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.error"],
	description: "An exception thrown by the derived function propagates to the reader; it is rethrown on later reads until a dependency changes",
	kind: 'runtime',
	test({ assert, target, logs }) {
		const [read, inc] = target.querySelectorAll('button');
		read.click();
		inc.click();
		read.click();
		read.click();
		inc.click();
		read.click();
		assert.deepEqual(logs, ['compute', 0, 'compute', 'boom', 'boom', 'compute', 2]);
	}
});
