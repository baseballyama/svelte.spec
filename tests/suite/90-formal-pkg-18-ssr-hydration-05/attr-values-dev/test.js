import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair'],
	description: "In development mode, dynamic attributes get the client value when it differs, is null or undefined, or when the server did not render them, without a warning (hydrate only: hydrates with values that differ from the server render)",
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
				{ el: 'p', old: 0, attrs: { id: 'client', lang: 'client', role: 'note' }, kids: ['client'] },
				{ el: 'a', old: 1, attrs: { 'data-b': 'false', 'data-n': '0', href: 'client' }, kids: [] },
				{ el: 'button', old: 2, attrs: { title: '0' }, kids: [] },
				{ el: 'button', old: 3, attrs: { disabled: '', title: 'client' }, kids: [] }
			],
			after: []
		})
});
