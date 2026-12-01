import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.forward-reference-runes.lazy"],
	description: "In runes mode, outside development mode, a const tag that reads a later const tag of the same fragment does not throw (client only: server rendering throws a ReferenceError); the value read is unspecified",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":false},

	test({ target, assert, logs }) {
		assert.equal(target.querySelector('p').textContent, 'rendered');
		assert.deepEqual(logs, []);
	}
});
