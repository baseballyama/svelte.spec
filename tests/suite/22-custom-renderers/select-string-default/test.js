import { defineTest } from '#harness';
import { fileURLToPath } from 'node:url';
import { serialize } from './renderer.js';

export default defineTest({
	spec: ['renderer.select.string', 'renderer.select.attribute', 'renderer.select.attribute-null'],
	description: 'A string option is the default renderer module of every component; customRenderer in svelte:options overrides it, and null selects the DOM',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: fileURLToPath(new URL('./default-renderer.js', import.meta.url)) } },
	html: '<div><default-root></default-root></div> <div><custom-root></custom-root></div>',
	ssrHtml: '<div></div> <div></div>',
	test({ assert, target }) {
		assert.equal(serialize(target), '<div><default-root><box>default</box></default-root></div> <div><custom-root><box>own</box></custom-root></div>');
	}
});
