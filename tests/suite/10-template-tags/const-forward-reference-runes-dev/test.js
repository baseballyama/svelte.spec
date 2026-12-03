import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.forward-reference-runes"],
	description: "In runes mode and development mode, a const tag that reads a later const tag of the same fragment throws a ReferenceError (client, caught by a boundary; server rendering throws, which const-forward-reference-server checks, so hydrate cannot start)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	html: "",

	test({ assert, logs }) {
		assert.deepEqual(logs, ['ReferenceError']);
	}
});
