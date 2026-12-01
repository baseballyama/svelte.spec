import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.css.not-injected"],
	description: "The styles of a component that uses a custom renderer are not injected into the document, even with css: \"injected\"",
	kind: 'runtime',
	compileOptions: { css: 'injected', experimental: { customRenderer: true } },
		modes: ['client', 'hydrate'],
		html: '<custom-root></custom-root> <hr>',
		test({ assert, logs }) {
			assert.deepEqual(logs, [0]);
		}
});
