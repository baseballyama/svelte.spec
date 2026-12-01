import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.textarea.value-attribute","html.textarea.server"],
	description: "A value attribute sets the value of a textarea; the server renders it as content",
	kind: "runtime",
	html: "<textarea></textarea>",
	ssrHtml: "<textarea>&lt;x> &amp; y</textarea>",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('textarea').value, '<x> & y');
	}
});
