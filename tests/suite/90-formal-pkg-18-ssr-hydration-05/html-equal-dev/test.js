import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.html.no-warning'],
	description: "In development mode, {@html} values equal to those of the server, also a number and an empty value, emit no hydration_html_changed, whatever else differs (hydrate only: tests hydration)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', null], ['c', null]],
			scripts: [['root', null], ['c', null]],
			ran: [],
			warnings: [],
			dom: [
				{
					el: 'div',
					old: 0,
					attrs: { title: 'client' },
					kids: [{ html: '<b data-raw="">a &amp; b</b>' }]
				},
				{ html: '<b data-raw="">a &amp; b</b>' },
				{ el: 'p', old: 1, attrs: {}, kids: ['client'] },
				{ el: 'div', old: 2, attrs: {}, kids: [{ el: 'i', old: 3, attrs: {}, kids: [] }] },
				{ html: '<b data-raw="">a &amp; b</b>' }
			],
			after: []
		})
});
