import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.timing"],
	description: "When an action is called the element is in the document with its attributes, class:/style: directives and content applied",
	kind: 'runtime',
	html: '<section><div id="world" class="big" style="color: red;"><b>hello world</b></div></section>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [[true, 'SECTION', 'world', 'big', 'red', '<b>hello world</b>']]);
	}
});
