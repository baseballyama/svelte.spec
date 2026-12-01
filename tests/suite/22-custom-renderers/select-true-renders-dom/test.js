import { defineTest } from '#harness';
import { serialize, find, findAll, fire, types } from './renderer.js';

export default defineTest({
	spec: ["renderer.select.true"],
	description: "With experimental.customRenderer: true, a component without a customRenderer attribute renders to the DOM",
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
		html: '<p class="x">1</p><b>html</b>',
		test({ assert, target }) {
			assert.ok(target.querySelector('p') instanceof HTMLParagraphElement);
		}
});
