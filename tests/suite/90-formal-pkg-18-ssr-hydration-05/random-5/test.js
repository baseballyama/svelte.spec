import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'hydrate.html.no-warning', 'hydrate.effects', 'hydrate.props-id'],
	description: "A random component tree with different values: attributes and properties are repaired, only differing {@html} and src values are reported, in development mode, callbacks run at the next flush with the elements of the server output, and $props.id() has the value of the server (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', 's1'], ['c2', 's2'], ['c5', 's3']],
			scripts: [['root', 's1'], ['c2', 's2'], ['c5', 's3']],
			ran: [
				['action', 'u6', 0],
				['attachment', 'u8', 2],
				['attachment', 'u9', 2],
				['attachment', 'u11', 1],
				['action', 'u12', 1],
				['action', 'u22', 6],
				['action', 'u24', 12],
				['attachment', 'u25', 12],
				['onMount', 'e3', null],
				['effect', 'e4', null],
				['onMount', 'e1', null]
			],
			warnings: [],
			dom: [
				{
					el: 'span',
					old: 0,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['client a']
				},
				{
					el: 'div',
					old: 1,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: [
						{ el: 'p', old: 2, attrs: { id: 'client a' }, kids: ['t7-server b'] },
						{ el: 'input', old: 3, attrs: { type: 'checkbox' }, kids: [], checked: false },
						{ el: 'span', old: 4, attrs: {}, kids: ['t10-0'] }
					]
				},
				{ el: 'p', old: 5, attrs: { 'data-n': '0', role: 'x' }, kids: ['t13-0'] },
				{ el: 'img', old: 6, attrs: { alt: '', src: 'https://a.test/server' }, kids: [] },
				{ el: 'button', old: 7, attrs: {}, kids: ['t23-0'] },
				{ el: 'p', old: 8, attrs: { id: 'client a' }, kids: ['client a'] },
				{
					el: 'div',
					old: 9,
					attrs: {},
					kids: [
						{ el: 'img', old: 10, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
						{ el: 'button', old: 11, attrs: { disabled: '' }, kids: ['0'] }
					]
				},
				{
					el: 'p',
					old: 12,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['client a']
				},
				{
					el: 'span',
					old: 13,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['t26-0']
				},
				{ el: 'span', old: 14, attrs: {}, kids: ['server b'] },
				{ el: 'input', old: 15, attrs: {}, kids: [], value: '0' }
			],
			after: []
		})
});
