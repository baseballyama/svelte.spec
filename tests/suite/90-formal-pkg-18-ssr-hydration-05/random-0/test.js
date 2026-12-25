import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'hydrate.html.no-warning', 'hydrate.effects', 'hydrate.props-id'],
	description: "A random component tree with different values: attributes and properties are repaired, only differing {@html} and src values are reported, in development mode, callbacks run at the next flush with the elements of the server output, and $props.id() has the value of the server (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', 's1'], ['c9', 's2']],
			scripts: [['root', 's1']],
			ran: [
				['action', 'u19', 'new'],
				['attachment', 'u20', 'new'],
				['attachment', 'u22', 'new'],
				['attachment', 'u24', 'new'],
				['action', 'u25', 'new'],
				['action', 'u26', 'new'],
				['attachment', 'u28', 12],
				['action', 'u29', 12]
			],
			warnings: [],
			dom: [
				{ el: 'p', old: 'new', attrs: { id: 'client a' }, kids: ['t18-client b'] },
				{ el: 'input', old: 'new', attrs: { title: 'client z' }, kids: [], value: '2' },
				{
					el: 'div',
					old: 'new',
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: [
						{
							el: 'span',
							old: 'new',
							attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
							kids: ['t21-2']
						},
						{ el: 'span', old: 'new', attrs: { id: 'client a' }, kids: ['t23-client b'] }
					]
				},
				{ el: 'button', old: 10, attrs: { title: 'client z' }, kids: ['t27-2'] },
				{ el: 'input', old: 11, attrs: { title: 'client z' }, kids: [], value: '2' },
				{ el: 'button', old: 12, attrs: { title: 'client z' }, kids: ['2'] }
			],
			after: []
		})
});
