import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.not-callable","effect.pre.init"],
	description: "A $effect.pre whose argument is not callable throws a TypeError when it runs, which is synchronously during the initialization of the component; the error reaches the enclosing error boundary",
	kind: "runtime",
	modes: ["client","hydrate"],
	html: "<p>failed</p>",
	test({ assert, logs }) {
		assert.deepEqual(logs, ['before', true]);
	}
});
