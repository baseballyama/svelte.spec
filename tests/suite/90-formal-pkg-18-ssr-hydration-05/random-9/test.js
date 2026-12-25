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
			server: [['root', 's1'], ['c3', null], ['c6', 's2'], ['c13', 's3']],
			scripts: [['root', 's1'], ['c3', null], ['c6', 's2'], ['c13', 's3']],
			ran: [
				['action', 'u7', 0],
				['attachment', 'u8', 0],
				['onMount', 'e4', null],
				['onMount', 'e5', null],
				['attachment', 'u17', 6],
				['attachment', 'u18', 3],
				['attachment', 'u19', 3],
				['action', 'u21', 7],
				['effect', 'e14', null],
				['effect', 'e15', null],
				['attachment', 'u23', 9],
				['action', 'u25', 12],
				['action', 'u28', 14],
				['action', 'u29', 14],
				['action', 'u31', 11],
				['effect', 'e1', null],
				['onMount', 'e2', null]
			],
			warnings: ['hydration_attribute_changed'],
			dom: [
				{ el: 'img', old: 0, attrs: { alt: '', src: 'https://a.test/server' }, kids: [] },
				{ el: 'button', old: 1, attrs: { disabled: '' }, kids: ['t9-client b'] },
				{ el: 'div', old: 2, attrs: {}, kids: [{ html: '<b data-raw="">same</b>' }] },
				{
					el: 'div',
					old: 3,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: [
						{ el: 'input', old: 4, attrs: {}, kids: [], value: 'client a' },
						{ el: 'img', old: 5, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
						{
							el: 'span',
							old: 6,
							attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
							kids: ['t16-2']
						}
					]
				},
				{
					el: 'p',
					old: 7,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['t20-client a']
				},
				{ el: 'input', old: 8, attrs: {}, kids: [], value: 'client a' },
				{
					el: 'p',
					old: 9,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['t22-client b']
				},
				{ el: 'input', old: 10, attrs: { type: 'checkbox' }, kids: [], checked: true },
				{
					el: 'div',
					old: 11,
					attrs: { 'data-n': '2', role: 'x' },
					kids: [
						{ el: 'input', old: 12, attrs: { type: 'checkbox' }, kids: [], checked: false },
						{ el: 'span', old: 13, attrs: { 'data-n': '2', role: 'x' }, kids: ['t26-client b'] },
						{ el: 'p', old: 14, attrs: { id: 'client a' }, kids: ['t27-client a'] },
						{
							el: 'div',
							old: 15,
							attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
							kids: [
								{ el: 'button', old: 16, attrs: {}, kids: ['t30-client a'] },
								{ el: 'img', old: 17, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
								{ el: 'button', old: 18, attrs: {}, kids: ['client b'] }
							]
						}
					]
				}
			],
			after: []
		})
});
