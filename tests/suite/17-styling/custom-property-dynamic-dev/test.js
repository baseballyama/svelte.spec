import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.dynamic","css.custom-property.nullish","css.custom-property.server"],
	description: "In dev mode, custom properties are updated, and nullish or empty values are not set (the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ target, assert, flushSync }) {
		const wrapper = /** @type {HTMLElement} */ (target.querySelector('svelte-css-wrapper'));
		assert.deepEqual(clientDecls(wrapper), ['display: contents', '--color: red']);
		assert.htmlEqual(wrapper.innerHTML, '<p>child</p>');
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.equal(wrapper.style.getPropertyValue('--color'), 'blue');
		assert.equal(wrapper.style.getPropertyValue('--n'), 'x');
		b.click();
		flushSync();
		assert.equal(wrapper.style.getPropertyValue('--color'), '');
		assert.equal(wrapper.style.getPropertyValue('--n'), '');
		assert.equal(wrapper.style.display, 'contents');
		assert.equal(target.querySelector('svelte-css-wrapper'), wrapper);
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['display: contents', '--color: red']]);
		assert.htmlEqual(stripServer(html), '<button>a</button> <button>b</button> <svelte-css-wrapper><p>child</p></svelte-css-wrapper>');
	}
});
