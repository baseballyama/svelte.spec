import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'hydrate.html.no-warning'],
	description: "With the values of the server, hydration changes nothing and emits no warning in development mode (hydrate only: tests hydration)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', null]],
			scripts: [['root', null]],
			ran: [],
			warnings: [],
			dom: [
				{
					el: 'p',
					old: 0,
					attrs: { 'data-n': '0', id: 'https://a.test/x', title: 't' },
					kids: ['t-https://a.test/x']
				},
				{ el: 'input', old: 1, attrs: {}, kids: [], value: 'https://a.test/x' },
				{ el: 'img', old: 2, attrs: { alt: '', src: 'https://a.test/x' }, kids: [] },
				{ el: 'div', old: 3, attrs: {}, kids: [{ html: '<b data-raw="">b</b>' }] }
			],
			after: []
		})
});
