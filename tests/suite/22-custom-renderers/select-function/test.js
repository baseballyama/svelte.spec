import { defineTest } from '#harness';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.select.function', 'renderer.select.attribute'],
	description: 'A function option is called with the filename of each component and returns its renderer module or null; customRenderer in svelte:options takes precedence',
	kind: 'runtime',
	compileOptions: {
		experimental: {
			customRenderer: ({ filename }) => (/[\\/]Scene\.svelte$/.test(filename) ? './renderer.js' : /[\\/]Other\.svelte$/.test(filename) ? './renderer.js' : null)
		}
	},
	html: '<p>dom</p> <div><custom-root></custom-root></div> <div><r2-root></r2-root></div>',
	ssrHtml: '<p>dom</p> <div></div> <div></div>',
	test({ assert, target }) {
		assert.ok(target.querySelector('p') instanceof HTMLParagraphElement);
		assert.equal(serialize(target), '<p>dom</p> <div><custom-root><box>scene</box></custom-root></div> <div><r2-root><box>other</box></r2-root></div>');
	}
});
