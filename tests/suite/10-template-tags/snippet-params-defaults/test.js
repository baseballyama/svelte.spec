import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.defaults"],
	description: "A default value is used when the argument is undefined and is not evaluated otherwise; it can reference earlier parameters",
	kind: "runtime",
	html: "<p>1 2</p><p>1 2</p><p>1 null</p><p>1 5</p>",

	test({ assert, logs }) {
		assert.deepEqual(logs, ['default 2', 'default 2']);
	}
});
