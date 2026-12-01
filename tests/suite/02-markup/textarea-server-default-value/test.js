import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.textarea.server-default-value"],
	description: "defaultValue of a textarea is its content on the client and on the server (expected to fail in server mode on the reference, which renders an empty textarea)",
	kind: "runtime",
	html: "<textarea>t</textarea>",
	test: ({ target, assert }) => {
		const textarea = target.querySelector('textarea');
		assert.equal(textarea.defaultValue, 't');
		assert.equal(textarea.value, 't');
	}
});
