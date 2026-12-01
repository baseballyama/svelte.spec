import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.tdz"],
	description: "A declaration tag that reads a later declaration tag of the same fragment throws a ReferenceError",
	kind: "runtime",
	modes: ["client"],
	html: "",

	test({ assert, logs }) {
		assert.deepEqual(logs, ['ReferenceError']);
	}
});
