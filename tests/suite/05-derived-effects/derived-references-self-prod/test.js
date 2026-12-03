import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.self-reference"],
	description: "Outside dev mode, reading a derived that references itself still throws an exception (which exception is implementation-defined). The derived is only read by an event handler, so the server render does not read it",
	kind: 'runtime',
	html: '<button>read</button>',
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['threw']);
	}
});
