import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'Server rendering does not evaluate the condition of an else-if branch when an earlier condition is true, evaluates the conditions of an if/else-if chain up to the first true one, and evaluates once each, in document order: the argument of a render tag (read twice by the snippet), the this expression of svelte:element, a const tag (read twice), and a spread attribute of a component element (whose prop the child reads twice)',
	kind: 'ssr',
	html: '<p>a</p> <p>d</p> <u>render-arg render-arg</u> <section>element-body</section> <i>const const</i> <em>v v</em> <span>last</span>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['if-a', 'if-c', 'if-d', 'render-arg', 'this', 'element-body', 'const', 'component-spread', 'last']);
	}
});
