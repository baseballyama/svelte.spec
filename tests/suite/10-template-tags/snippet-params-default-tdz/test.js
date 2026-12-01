import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.defaults-tdz.lazy"],
	description: "Outside development mode, a default value that reads a later parameter does not throw (client only: server rendering throws a ReferenceError); the value read is unspecified",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":false},

	test({ target, assert, logs }) {
		assert.equal(target.querySelector('p').textContent, '1');
		assert.deepEqual(logs, []);
	}
});
