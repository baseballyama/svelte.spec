import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.lazy", "derived.server"],
	description: "A derived that is never read is never evaluated; it is evaluated at its first read. On the server, a derived created during the render and never read is not evaluated",
	kind: 'runtime',
	html: '<button>read</button>',
	test({ assert, target, logs }) {
		assert.deepEqual(logs, []);
		target.querySelector('button').click();
		assert.deepEqual(logs, ['compute', 2]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
