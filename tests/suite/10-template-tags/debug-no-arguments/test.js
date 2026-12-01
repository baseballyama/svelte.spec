import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.log", "debug.syntax"],
	description: "A debug tag without arguments (also glued to an argument without white space) logs when the fragment is instantiated",
	kind: "runtime",
	modes: ["client"],

	test({ assert, logs }) {
		assert.deepEqual(logs, [{}, { x: 3 }]);
	}
});
