import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'hydrate.html.no-warning', 'hydrate.effects', 'hydrate.props-id'],
	description: "A random component tree with different values: attributes and properties are repaired, only differing {@html} and src values are reported, in development mode, callbacks run at the next flush with the elements of the server output, and $props.id() has the value of the server (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', 's1']],
			scripts: [['root', 's1']],
			ran: [['onMount', 'e1', null], ['onMount', 'e2', null]],
			warnings: [],
			dom: [
				{ el: 'input', old: 0, attrs: { type: 'checkbox' }, kids: [], checked: false },
				{ el: 'input', old: 1, attrs: { type: 'checkbox' }, kids: [], checked: false },
				{ el: 'span', old: 2, attrs: { id: 'client a' }, kids: ['t3-server b'] },
				't4-client a'
			],
			after: []
		})
});
