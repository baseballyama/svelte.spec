import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'hydrate.html.no-warning', 'hydrate.effects', 'hydrate.props-id'],
	description: "A random component tree with different values: attributes and properties are repaired, only differing {@html} and src values are reported, in development mode, callbacks run at the next flush with the elements of the server output, and $props.id() has the value of the server (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_attribute_changed'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', 's1'], ['c1', null], ['c3', null], ['c10', 's2']],
			scripts: [['root', 's1'], ['c1', null], ['c3', null], ['c10', 's2']],
			ran: [
				['action', 'u6', 0],
				['attachment', 'u7', 0],
				['attachment', 'u9', 3],
				['action', 'u12', 4],
				['action', 'u14', 7],
				['action', 'u15', 7],
				['action', 'u16', 8],
				['attachment', 'u17', 9],
				['attachment', 'u18', 9],
				['onMount', 'e4', null],
				['effect', 'e5', null],
				['action', 'u22', 13],
				['action', 'u23', 13],
				['action', 'u24', 14],
				['attachment', 'u25', 14],
				['action', 'u27', 18],
				['attachment', 'u28', 19],
				['attachment', 'u29', 19],
				['action', 'u30', 20],
				['attachment', 'u31', 20],
				['action', 'u33', 22],
				['attachment', 'u34', 23],
				['attachment', 'u35', 24],
				['action', 'u36', 24],
				['action', 'u38', 25],
				['attachment', 'u39', 11],
				['action', 'u40', 11],
				['effect', 'e2', null],
				['action', 'u42', 26],
				['action', 'u43', 26]
			],
			warnings: ['hydration_attribute_changed'],
			dom: [
				{ el: 'span', old: 0, attrs: {}, kids: ['server b'] },
				{ el: 'img', old: 1, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
				{ el: 'img', old: 2, attrs: { alt: '', src: 'https://a.test/server' }, kids: [] },
				{ el: 'button', old: 3, attrs: { disabled: '' }, kids: ['t8-server b'] },
				{ el: 'span', old: 4, attrs: { 'data-n': '0', role: 'x' }, kids: ['t11-0'] },
				{
					el: 'div',
					old: 5,
					attrs: {},
					kids: [
						{
							el: 'p',
							old: 6,
							attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
							kids: ['t13-0']
						},
						{ el: 'button', old: 7, attrs: { disabled: '' }, kids: ['server b'] },
						{ el: 'input', old: 8, attrs: { type: 'checkbox' }, kids: [], checked: true }
					]
				},
				{ el: 'input', old: 9, attrs: { type: 'checkbox' }, kids: [], checked: true },
				{ el: 'p', old: 10, attrs: {}, kids: ['t19-client a'] },
				{
					el: 'div',
					old: 11,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: [
						{ el: 'button', old: 12, attrs: { disabled: '' }, kids: ['t20-server b'] },
						{
							el: 'span',
							old: 13,
							attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
							kids: ['t21-client a']
						},
						{ el: 'input', old: 14, attrs: {}, kids: [], value: '0' },
						{
							el: 'div',
							old: 15,
							attrs: { 'data-n': '0', role: 'x' },
							kids: [
								{
									el: 'div',
									old: 16,
									attrs: {},
									kids: [
										{ el: 'p', old: 17, attrs: {}, kids: ['t26-server b'] },
										{ el: 'input', old: 18, attrs: {}, kids: [], value: 'client a' }
									]
								},
								{ el: 'input', old: 19, attrs: {}, kids: [], value: '0' },
								{ el: 'img', old: 20, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
								{
									el: 'div',
									old: 21,
									attrs: { 'data-n': '0', role: 'x' },
									kids: [
										{ el: 'span', old: 22, attrs: { id: 'client a' }, kids: ['t32-client a'] },
										{ el: 'input', old: 23, attrs: { type: 'checkbox' }, kids: [], checked: true },
										{ el: 'input', old: 24, attrs: { type: 'checkbox' }, kids: [], checked: true },
										{ el: 'button', old: 25, attrs: { disabled: '' }, kids: ['t37-0'] }
									]
								}
							]
						}
					]
				},
				{ el: 'button', old: 26, attrs: { disabled: '' }, kids: ['t41-client a'] }
			],
			after: []
		})
});
