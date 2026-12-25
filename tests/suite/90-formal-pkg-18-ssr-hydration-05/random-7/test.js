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
			server: [['root', 's1'], ['c1', 's2'], ['c3', 's3']],
			scripts: [['root', 's1'], ['c1', 's2']],
			ran: [
				['attachment', 'u23', 18],
				['action', 'u24', 18],
				['action', 'u26', 19],
				['action', 'u27', 19],
				['onMount', 'e2', null]
			],
			warnings: [],
			dom: [
				{ el: 'img', old: 18, attrs: { alt: '', src: 'https://a.test/same' }, kids: [] },
				{ el: 'span', old: 19, attrs: { 'data-n': '0', role: 'x' }, kids: ['t25-0'] },
				{ el: 'p', old: 20, attrs: { id: 'client a' }, kids: ['0'] },
				{ el: 'input', old: 21, attrs: {}, kids: [], value: '0' },
				{ el: 'input', old: 22, attrs: { type: 'checkbox' }, kids: [], checked: false }
			],
			after: []
		})
});
