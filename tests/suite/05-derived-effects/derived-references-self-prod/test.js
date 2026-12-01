import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.self-reference"],
	description: "Outside dev mode, reading a derived that references itself still throws an exception (client only; which exception is implementation-defined)",
	kind: 'runtime',
	modes: ['client'],
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['threw']);
	}
});
