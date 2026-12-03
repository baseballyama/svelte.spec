import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.attr.custom-properties-dom-content', 'renderer.cross.embed', 'css.custom-property.wrapper', 'css.custom-property.dynamic'],
	description: 'A custom renderer component with custom properties in DOM content is wrapped in a DOM svelte-css-wrapper element with display: contents and the custom properties; its crossing is created inside the wrapper, and the wrapper style is updated',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	testServer({ html, assert }) {
		assert.match(html, /<svelte-css-wrapper[^>]*--color:\s*red/);
	},
	test({ assert, target, flushSync }) {
		const wrapper = target.querySelector('div > svelte-css-wrapper');
		assert.ok(wrapper);
		assert.equal(wrapper.style.display, 'contents');
		assert.equal(wrapper.style.getPropertyValue('--color').trim(), 'red');
		const roots = target.querySelectorAll('custom-root');
		assert.equal(roots.length, 1);
		assert.equal(roots[0].parentNode, wrapper);
		assert.equal(serialize(roots[0].__root), '<box>scene</box>');
		target.querySelector('button').click();
		flushSync();
		assert.equal(wrapper.style.getPropertyValue('--color').trim(), 'blue');
		assert.equal(target.querySelector('custom-root'), roots[0]);
	}
});
