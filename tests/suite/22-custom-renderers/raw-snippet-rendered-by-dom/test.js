import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.snippet.raw","renderer.snippet.mismatch"],
	description: "A snippet created with createRawSnippet can pass through a custom renderer component and be rendered by DOM content",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<custom-root></custom-root> <hr>',
		ssrHtml: '<hr>',
		test({ assert, target }) {
			assert.equal(serialize(target), '<custom-root><box><dom-host><p><b>raw</b></p></dom-host></box></custom-root> <hr></hr>');
		}
});
