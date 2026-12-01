import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.textarea.server"],
	description: "A dynamic value starting with a line feed is rendered with an extra line feed (expected to fail in server mode on the reference, which adds it only for a leading text chunk)",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('textarea').value, '\nx');
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes('<textarea>\n\nx</textarea>'));
	}
});
