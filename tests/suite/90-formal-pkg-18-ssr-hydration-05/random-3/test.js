import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'hydrate.html.no-warning', 'hydrate.effects', 'hydrate.props-id'],
	description: "A random component tree with different values: attributes and properties are repaired, only differing {@html} and src values are reported, in development mode, callbacks run at the next flush with the elements of the server output, and $props.id() has the value of the server (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_attribute_changed', 'hydration_attribute_changed'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', 's1'], ['c1', null], ['c2', 's2'], ['c4', 's3']],
			scripts: [['root', 's1'], ['c1', null], ['c2', 's2'], ['c4', 's3']],
			ran: [
				['attachment', 'u7', 0],
				['action', 'u9', 1],
				['action', 'u10', 1],
				['action', 'u13', 6],
				['attachment', 'u14', 9],
				['attachment', 'u15', 9],
				['attachment', 'u17', 10],
				['action', 'u19', 11],
				['effect', 'e5', null],
				['effect', 'e6', null],
				['attachment', 'u20', 13],
				['attachment', 'u22', 14],
				['effect', 'e3', null],
				['action', 'u23', 15],
				['attachment', 'u24', 15],
				['attachment', 'u26', 16],
				['action', 'u27', 16],
				['action', 'u29', 17],
				['attachment', 'u30', 17],
				['action', 'u31', 18]
			],
			warnings: ['hydration_attribute_changed', 'hydration_attribute_changed'],
			dom: [
				{ el: 'input', old: 0, attrs: {}, kids: [], value: '2' },
				{ el: 'span', old: 1, attrs: { id: 'client a' }, kids: ['t8-server b'] },
				{ el: 'p', old: 2, attrs: {}, kids: ['t11-client a'] },
				{
					el: 'div',
					old: 3,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: [
						{ el: 'button', old: 4, attrs: {}, kids: ['t12-2'] },
						{
							el: 'p',
							old: 5,
							attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
							kids: ['2']
						},
						{ el: 'img', old: 6, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
						{
							el: 'div',
							old: 7,
							attrs: {},
							kids: [
								{ el: 'img', old: 8, attrs: { alt: '', src: 'https://a.test/server' }, kids: [] },
								{ el: 'img', old: 9, attrs: { alt: '', src: 'https://a.test/server' }, kids: [] },
								{
									el: 'p',
									old: 10,
									attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
									kids: ['t16-server b']
								},
								{ el: 'button', old: 11, attrs: {}, kids: ['t18-client a'] }
							]
						}
					]
				},
				{ el: 'button', old: 12, attrs: { disabled: '' }, kids: ['client a'] },
				{ el: 'img', old: 13, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
				{ el: 'button', old: 14, attrs: {}, kids: ['t21-2'] },
				{ el: 'button', old: 15, attrs: {}, kids: ['server b'] },
				{ el: 'p', old: 16, attrs: { id: 'client a' }, kids: ['t25-server b'] },
				{ el: 'p', old: 17, attrs: { id: 'client a' }, kids: ['t28-client a'] },
				{ el: 'img', old: 18, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] }
			],
			after: []
		})
});
