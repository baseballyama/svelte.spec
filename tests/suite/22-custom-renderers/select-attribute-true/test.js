import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.select.attribute', 'renderer.select.true'],
	description: 'With the option true, a String customRenderer attribute selects the renderer module of the component, and a component without the attribute renders to the DOM',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	html: '<p>dom</p> <div><custom-root></custom-root></div>',
	ssrHtml: '<p>dom</p> <div></div>',
	test({ assert, target }) {
		assert.ok(target.querySelector('p') instanceof HTMLParagraphElement);
		assert.equal(serialize(target), '<p>dom</p> <div><custom-root><box>scene</box></custom-root></div>');
	}
});
