import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'In legacy mode, server rendering evaluates the value of a component attribute (read twice by the child), a spread attribute, class: and style: directives, the expression of an html tag and the expression of an await block exactly once each, in document order (except within one start tag)',
	kind: 'ssr',
	html: '<em>prop prop</em> <div title="spread" class="on" style="color: red;"></div> <p><b>html</b></p> <span>pending</span> <span>last</span>',
	testServer({ logs, assert }) {
		// the order of the class: and style: directives and the attributes of one start tag is implementation-defined
		const order = [...logs.slice(0, 1), ...logs.slice(1, 4).sort(), ...logs.slice(4)];
		assert.deepEqual(order, ['prop', 'class', 'spread', 'style', 'html', 'await', 'pending', 'last']);
	}
});
