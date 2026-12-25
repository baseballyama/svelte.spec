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
			server: [['root', 's1'], ['c4', null], ['c10', null]],
			scripts: [['root', 's1'], ['c4', null], ['c10', null]],
			ran: [
				['attachment', 'u2', 1],
				['attachment', 'u3', 1],
				['attachment', 'u6', 2],
				['action', 'u7', 2],
				['onMount', 'e5', null],
				['action', 'u9', 5],
				['attachment', 'u11', 6],
				['attachment', 'u14', 8],
				['action', 'u16', 9],
				['attachment', 'u17', 9],
				['action', 'u39', 11],
				['attachment', 'u40', 11],
				['attachment', 'u42', 12],
				['attachment', 'u43', 12],
				['effect', 'e1', null]
			],
			warnings: [],
			dom: [
				{ el: 'div', old: 0, attrs: {}, kids: [{ html: '<b data-raw="">server</b>' }] },
				{ el: 'button', old: 1, attrs: {}, kids: ['0'] },
				{ el: 'button', old: 2, attrs: {}, kids: ['client a'] },
				{
					el: 'span',
					old: 3,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['client a']
				},
				{ el: 'input', old: 4, attrs: { type: 'checkbox' }, kids: [], checked: true },
				{ el: 'p', old: 5, attrs: { 'data-n': '0', role: 'x' }, kids: ['t8-0'] },
				{ el: 'input', old: 6, attrs: {}, kids: [], value: 'client a' },
				{ el: 'span', old: 7, attrs: {}, kids: ['t12-client a'] },
				{
					el: 'span',
					old: 8,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['t13-server b']
				},
				{ el: 'span', old: 9, attrs: { 'data-n': '0', role: 'x' }, kids: ['t15-server b'] },
				{
					el: 'span',
					old: 10,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['0']
				},
				{ el: 'img', old: 11, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
				{ el: 'button', old: 12, attrs: { disabled: '' }, kids: ['t41-client a'] }
			],
			after: []
		})
});
