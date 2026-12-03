import { defineTest } from '#harness';

// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? ' !important' : ''}`)
			.sort()
	);
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["style.shorthand", "style.server"],
	description: "Server rendering of a shorthand style: directive whose name is a store subscription reads the store and converts its value with StyleDirectiveString (server mode only; client mode is tested by style-shorthand-store)",
	kind: 'runtime',
	modes: ['server'],
	testServer({ html, assert, logs }) {
		// the CSS name is `$color`, which is not a CSS property: the value is observed through its conversion to a String (how often it is converted is implementation-defined)
		assert.ok(logs.includes('toString'));
		assert.deepEqual(logs.filter((l) => l !== 'toString'), ['subscribe', 'unsubscribe']);
		assert.ok(logs.indexOf('toString') < logs.indexOf('unsubscribe'));
		assert.deepEqual(styles(parse(html), 'p'), [[]]);
	}
});
