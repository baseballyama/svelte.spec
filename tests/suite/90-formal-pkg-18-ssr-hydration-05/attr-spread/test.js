import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair'],
	description: "The keys of a spread object get the client value, the last one of a name in source order: changed, null, undefined and new keys, boolean attributes (hydrate only: hydrates with values that differ from the server render)",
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
					attrs: { 'data-n': '0', 'data-new': 'false', lang: 'client', title: 'client' },
					kids: []
				},
				{
					el: 'p',
					old: 1,
					attrs: { 'data-n': '0', 'data-new': 'false', id: 'client p', role: 'none', title: 'static' },
					kids: []
				},
				{ el: 'button', old: 2, attrs: { 'data-x': 'client', 'data-y': '' }, kids: [] }
			],
			after: []
		})
});
