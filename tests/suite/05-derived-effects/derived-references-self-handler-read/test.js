import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.self-reference"],
	description: "Outside development mode, a read of a derived that reads itself throws an exception that the reader can catch (the exception itself is implementation-defined)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['threw']);
	}
});
