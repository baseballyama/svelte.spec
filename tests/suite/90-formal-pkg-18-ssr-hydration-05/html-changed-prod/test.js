import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.html.no-warning', 'html-tag.hydrate.warning'],
	description: "In production mode, {@html} values that differ from those of the server emit no warning; a tag in a block for which the client selects the other branch emits none (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', null], ['c', null]],
			scripts: [['root', null], ['c', null]],
			ran: [],
			warnings: [],
			dom: [
				{ el: 'div', old: 0, attrs: {}, kids: [{ html: '<b data-raw="">a</b>' }] },
				{ html: '<b data-raw="">same</b>' },
				{ el: 'p', old: 1, attrs: {}, kids: [{ html: '<b data-raw="">b</b>' }] },
				{ html: '<b data-raw="">b2</b>' }
			],
			after: []
		})
});
