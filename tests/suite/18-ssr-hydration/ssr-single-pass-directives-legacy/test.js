import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'In legacy mode, server rendering evaluates the value of a component attribute (read twice by the child), a spread attribute, class: and style: directives, the expression of an html tag and the expression of an await block exactly once each, in document order',
	kind: 'ssr',
	html: '<em>prop prop</em> <div title="spread" class="on" style="color: red;"></div> <p><b>html</b></p> <span>pending</span> <span>last</span>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['prop', 'spread', 'class', 'style', 'html', 'await', 'pending', 'last']);
	}
});
