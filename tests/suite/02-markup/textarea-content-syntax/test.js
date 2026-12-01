import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.textarea.content","html.textarea.static-content"],
	description: "textarea content is text up to `</textarea>` (any case, attributes allowed); markup is not recognized",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('textarea').value, 'a <b>x</b> & c');
	}
});
