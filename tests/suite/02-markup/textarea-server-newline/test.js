import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.textarea.server"],
	description: "A value starting with a line feed keeps it after an HTML parser round trip",
	kind: "runtime",
	html: "<textarea></textarea>",
	ssrHtml: "<textarea>\n\nx</textarea>",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('textarea').value, '\nx');
	}
});
