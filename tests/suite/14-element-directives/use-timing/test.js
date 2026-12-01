import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.timing"],
	description: "When an action is called the element is in the document with its attributes, class:/style: directives and content applied",
	kind: 'runtime',
	test({ target, assert, logs }) {
		assert.htmlEqual(target.querySelector('section > div > b').outerHTML, '<b>hello world</b>');
		assert.deepEqual(logs, [[true, 'SECTION', 'world', 'big', 'red', '<b>hello world</b>']]);
	}
});
