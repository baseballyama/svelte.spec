import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.call"],
	description: "An attachment is called once, with the element as only argument and undefined as this, when the element is in the document with attributes, directives and content applied",
	kind: 'runtime',
	html: '<section><div id="x" class="big" style="color: red;"><b>content</b></div></section>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [[1, undefined, true, 'x', 'big', 'red', '<b>content</b>']]);
	}
});
