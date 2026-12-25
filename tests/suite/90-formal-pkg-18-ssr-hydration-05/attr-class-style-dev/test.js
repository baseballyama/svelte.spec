import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'attr.class.nullish'],
	description: "In development mode, class and style attributes, also in a spread object, get the client value: changed, null, undefined, the empty class String, and not rendered by the server, without a warning (hydrate only: hydrates with values that differ from the server render)",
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
				{ el: 'p', old: 0, attrs: { class: 'client a', title: 'client' }, kids: [] },
				{ el: 'p', old: 1, attrs: { title: 'client' }, kids: [] },
				{ el: 'p', old: 2, attrs: { title: 'client' }, kids: [] },
				{ el: 'p', old: 3, attrs: { title: 'client' }, kids: [] },
				{ el: 'p', old: 4, attrs: { class: 'client', title: 'client' }, kids: [] },
				{ el: 'p', old: 5, attrs: { class: '0', title: 'client' }, kids: [] },
				{ el: 'p', old: 6, attrs: { style: 'color: green;' }, kids: [] },
				{ el: 'p', old: 7, attrs: {}, kids: [] },
				{ el: 'p', old: 8, attrs: {}, kids: [] },
				{ el: 'p', old: 9, attrs: { style: 'color: green;' }, kids: [] },
				{ el: 'p', old: 10, attrs: { class: 'client', style: 'color: green;' }, kids: [] },
				{ el: 'p', old: 11, attrs: { class: 'client' }, kids: [] }
			],
			after: []
		})
});
