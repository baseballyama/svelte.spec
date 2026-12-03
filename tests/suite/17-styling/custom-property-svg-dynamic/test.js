import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.svg", "css.custom-property.dynamic", "css.custom-property.nullish", "css.custom-property.server"],
	description: "The custom properties of a g wrapper in SVG are updated, removed when they become null, and set again, and the wrapper is kept (ported from the reference test runtime-browser/component-css-custom-properties-dynamic-svg)",
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const g = /** @type {SVGGElement} */ (target.querySelector('svg > g'));
		assert.equal(g.namespaceURI, 'http://www.w3.org/2000/svg');
		assert.deepEqual(clientDecls(g), ['--rect-color: green', '--circle-color: red']);
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.equal(target.querySelector('svg > g'), g);
		assert.deepEqual(clientDecls(g), ['--rect-color: yellow']);
		b.click();
		flushSync();
		assert.equal(g.style.getPropertyValue('--rect-color'), 'yellow');
		assert.equal(g.style.getPropertyValue('--circle-color'), 'blue');
		assert.equal(g.style.display, '');
		assert.htmlEqual(stripClient(/** @type {Element} */ (target.querySelector('svg'))), '<g><g class="shape"><circle cx="5" cy="5" r="1"></circle><rect width="1" height="1"></rect></g></g>');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['--rect-color: green', '--circle-color: red']]);
		assert.htmlEqual(stripServer(html), '<button>a</button> <button>b</button> <svg><g><g class="shape"><circle cx="5" cy="5" r="1"></circle><rect width="1" height="1"></rect></g></g></svg>');
	}
});
