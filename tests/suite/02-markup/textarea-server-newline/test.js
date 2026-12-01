import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.textarea.server"],
	description: "A static value starting with a line feed is rendered with an extra line feed, so the HTML parser keeps it",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('textarea').value, '\nx');
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes('<textarea>\n\nx</textarea>'));
	}
});
