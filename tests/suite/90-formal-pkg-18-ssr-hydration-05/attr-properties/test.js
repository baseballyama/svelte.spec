import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair'],
	description: "The value and checked properties of inputs without bindings get the client value, also with spread attributes (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', null]],
			scripts: [['root', null]],
			ran: [],
			warnings: [],
			dom: [
				{
					el: 'div',
					old: 0,
					attrs: {},
					kids: [
						{ el: 'input', old: 1, attrs: { title: 'client' }, kids: [], value: 'client' },
						{ el: 'input', old: 2, attrs: { title: 'client' }, kids: [], value: '0' },
						{ el: 'input', old: 3, attrs: { title: 'client' }, kids: [], value: 'client' }
					]
				},
				{
					el: 'div',
					old: 4,
					attrs: {},
					kids: [
						{ el: 'input', old: 5, attrs: { type: 'checkbox' }, kids: [], checked: false },
						{ el: 'input', old: 6, attrs: { type: 'checkbox' }, kids: [], checked: true }
					]
				},
				{
					el: 'div',
					old: 7,
					attrs: {},
					kids: [
						{ el: 'input', old: 8, attrs: { type: 'checkbox' }, kids: [], checked: false },
						{
							el: 'input',
							old: 9,
							attrs: { title: 'client', type: 'checkbox' },
							kids: [],
							checked: true
						}
					]
				},
				{
					el: 'div',
					old: 10,
					attrs: {},
					kids: [{ el: 'input', old: 11, attrs: { title: 'client' }, kids: [], value: 'client' }]
				}
			],
			after: []
		})
});
