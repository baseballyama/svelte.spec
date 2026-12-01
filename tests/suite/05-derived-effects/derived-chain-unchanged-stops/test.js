import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.equality"],
	description: "A derived that depends on a derived whose value did not change is not re-evaluated",
	kind: 'runtime',
	html: '<button>inc</button><output>small</output>',
	test({ assert, target, logs, flushSync }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
