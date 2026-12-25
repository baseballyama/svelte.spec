import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.html.no-warning', 'html-tag.hydrate.warning'],
	description: "In development mode, {@html} values that differ from those of the server emit hydration_html_changed, one for each tag that differs; a tag in a block for which the client selects the other branch emits none (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_html_changed', 'hydration_html_changed'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', null], ['c', null]],
			scripts: [['root', null], ['c', null]],
			ran: [],
			warnings: ['hydration_html_changed', 'hydration_html_changed'],
			dom: [
				{ el: 'div', old: 0, attrs: {}, kids: [{ html: '<b data-raw="">a</b>' }] },
				{ html: '<b data-raw="">same</b>' },
				{ el: 'p', old: 1, attrs: {}, kids: [{ html: '<b data-raw="">b</b>' }] },
				{ html: '<b data-raw="">b2</b>' }
			],
			after: []
		})
});
