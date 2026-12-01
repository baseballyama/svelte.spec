import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.call"],
	description: "An attachment is called once, with the element as only argument and undefined as this, when the element is in the document with attributes, directives and content applied",
	kind: 'runtime',
	test({ target, assert, logs }) {
		assert.htmlEqual(target.querySelector('b').outerHTML, '<b>content</b>');
		assert.deepEqual(logs, [[1, undefined, true, 'x', 'big', 'red', '<b>content</b>']]);
	}
});
