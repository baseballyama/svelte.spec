import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'hydrate.html.no-warning', 'hydrate.effects', 'hydrate.props-id'],
	description: "A random component tree with different values: attributes and properties are repaired, only differing {@html} and src values are reported, in development mode, callbacks run at the next flush with the elements of the server output, and $props.id() has the value of the server (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', 's1'], ['c3', 's2'], ['c5', 's3'], ['c14', 's4']],
			scripts: [['root', 's1'], ['c3', 's2'], ['c5', 's3'], ['c14', 's4']],
			ran: [
				['attachment', 'u8', 1],
				['action', 'u10', 3],
				['action', 'u11', 3],
				['attachment', 'u12', 4],
				['action', 'u13', 5],
				['action', 'u16', 7],
				['action', 'u17', 7],
				['onMount', 'e6', null],
				['effect', 'e7', null],
				['onMount', 'e4', null],
				['attachment', 'u20', 12],
				['attachment', 'u22', 15],
				['attachment', 'u23', 15],
				['action', 'u24', 13],
				['action', 'u25', 13],
				['attachment', 'u26', 16],
				['action', 'u29', 19],
				['action', 'u30', 11],
				['action', 'u32', 20],
				['attachment', 'u33', 21],
				['attachment', 'u34', 21],
				['effect', 'e1', null],
				['onMount', 'e2', null]
			],
			warnings: [],
			dom: [
				{
					el: 'div',
					old: 0,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: [
						{ el: 'button', old: 1, attrs: { disabled: '', title: 'client z' }, kids: ['client a'] },
						{
							el: 'span',
							old: 2,
							attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
							kids: ['t9-client a']
						},
						{ el: 'input', old: 3, attrs: { title: 'client z' }, kids: [], value: 'client a' },
						{ el: 'input', old: 4, attrs: { title: 'client z' }, kids: [], value: 'client a' }
					]
				},
				{ el: 'span', old: 5, attrs: { 'data-n': '2', lang: 'client z', role: 'x' }, kids: ['2'] },
				{ el: 'span', old: 6, attrs: { id: 'client a' }, kids: ['client b'] },
				{
					el: 'span',
					old: 7,
					attrs: { 'data-n': '2', lang: 'client z', role: 'x' },
					kids: ['t15-client b']
				},
				{ el: 'input', old: 8, attrs: { type: 'checkbox' }, kids: [], checked: true },
				{
					el: 'span',
					old: 9,
					attrs: { 'data-n': '2', lang: 'client z', role: 'x' },
					kids: ['t18-2']
				},
				{ el: 'button', old: 10, attrs: { disabled: '', title: 'client z' }, kids: ['t19-client a'] },
				{
					el: 'div',
					old: 11,
					attrs: {},
					kids: [
						{ el: 'input', old: 12, attrs: { type: 'checkbox' }, kids: [], checked: true },
						{
							el: 'div',
							old: 13,
							attrs: { 'data-n': '2', lang: 'client z', role: 'x' },
							kids: [
								{ el: 'img', old: 14, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
								{ el: 'p', old: 15, attrs: { id: 'client a' }, kids: ['t21-client a'] }
							]
						},
						{ el: 'p', old: 16, attrs: { 'data-n': '2', lang: 'client z', role: 'x' }, kids: ['2'] },
						{
							el: 'div',
							old: 17,
							attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
							kids: [
								{
									el: 'span',
									old: 18,
									attrs: { 'data-n': '2', lang: 'client z', role: 'x' },
									kids: ['t27-2']
								},
								{ el: 'button', old: 19, attrs: { disabled: '', title: 'client z' }, kids: ['t28-2'] }
							]
						}
					]
				},
				{
					el: 'p',
					old: 20,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['t31-client a']
				},
				{ el: 'img', old: 21, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] }
			],
			after: []
		})
});
