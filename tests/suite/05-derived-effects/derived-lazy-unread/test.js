import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.lazy"],
	description: "A derived that is never read is never evaluated; it is evaluated at its first read",
	kind: 'runtime',
	html: '<button>read</button>',
	test({ assert, target, logs }) {
		assert.deepEqual(logs, []);
		target.querySelector('button').click();
		assert.deepEqual(logs, ['compute', 2]);
	}
});
