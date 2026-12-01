import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override.reset"],
	description: "A derived that is assigned before it was ever read still tracks its dependencies",
	kind: 'runtime',
	test({ assert, target, logs }) {
		const [assign, inc] = target.querySelectorAll('button');
		assign.click();
		inc.click();
		assert.deepEqual(logs, [100, 4]);
	}
});
