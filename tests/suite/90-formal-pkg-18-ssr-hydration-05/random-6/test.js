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
			server: [['root', 's1'], ['c3', 's2'], ['c6', null], ['c11', 's3'], ['c14', 's4']],
			scripts: [['root', 's1'], ['c3', 's2'], ['c6', null], ['c11', 's3']],
			ran: [
				['action', 'u9', 1],
				['action', 'u10', 1],
				['onMount', 'e7', null],
				['action', 'u13', 4],
				['onMount', 'e4', null],
				['effect', 'e5', null],
				['action', 'u44', 'new'],
				['action', 'u45', 'new'],
				['action', 'u47', 'new'],
				['attachment', 'u48', 32],
				['attachment', 'u49', 30],
				['attachment', 'u50', 33],
				['effect', 'e1', null],
				['onMount', 'e2', null]
			],
			warnings: [],
			dom: [
				{ el: 'div', old: 0, attrs: {}, kids: [{ html: '<b data-raw="">same</b>' }] },
				{ el: 'button', old: 1, attrs: { title: 'client z' }, kids: ['t8-0'] },
				{ el: 'img', old: 2, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
				{
					el: 'span',
					old: 3,
					attrs: { 'data-o': '2', 'data-q': 'client', title: 'client' },
					kids: ['t12-0']
				},
				{
					el: 'span',
					old: 4,
					attrs: { 'data-n': '0', lang: 'client z', role: 'x' },
					kids: ['client a']
				},
				{ el: 'div', old: 5, attrs: {}, kids: [{ html: '<b data-raw="">same</b>' }] },
				{
					el: 'div',
					old: 'new',
					attrs: { id: 'client a' },
					kids: [
						{ el: 'input', old: 'new', attrs: { type: 'checkbox' }, kids: [], checked: false },
						{ el: 'span', old: 'new', attrs: {}, kids: ['0'] },
						{ el: 'img', old: 'new', attrs: { alt: '', src: 'https://a.test/client' }, kids: [] }
					]
				},
				{ el: 'span', old: 'new', attrs: {}, kids: ['t46-client a'] },
				{ el: 'input', old: 'new', attrs: { type: 'checkbox' }, kids: [], checked: false },
				{
					el: 'div',
					old: 30,
					attrs: { 'data-n': '0', lang: 'client z', role: 'x' },
					kids: [
						{ el: 'input', old: 31, attrs: { title: 'client z' }, kids: [], value: '0' },
						{ el: 'img', old: 32, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] }
					]
				},
				{ el: 'p', old: 33, attrs: { id: 'client a' }, kids: ['client a'] }
			],
			after: []
		})
});
