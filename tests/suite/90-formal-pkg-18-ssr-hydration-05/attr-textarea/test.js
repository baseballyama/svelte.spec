import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'attr.runtime.hydration-remove-defaults'],
	description: "The value property of a textarea gets the client value, also when it is null or undefined, or when the server rendered none, and the text of the server is removed (hydrate only: hydrates with values that differ from the server render)",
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
				{ el: 'textarea', old: 0, attrs: { title: 'client' }, kids: [], value: 'client' },
				{ el: 'textarea', old: 1, attrs: { title: 'client' }, kids: [], value: '0' },
				{ el: 'textarea', old: 2, attrs: { title: 'client' }, kids: [], value: '' },
				{ el: 'textarea', old: 3, attrs: { title: 'client' }, kids: [], value: '' },
				{ el: 'textarea', old: 4, attrs: { title: 'client' }, kids: [], value: 'client' },
				{ el: 'textarea', old: 5, attrs: { title: 'client' }, kids: [], value: 'same' }
			],
			after: []
		})
});
