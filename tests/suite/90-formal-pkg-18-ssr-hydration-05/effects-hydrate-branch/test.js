import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.effects'],
	description: "After hydrate, effects, onMount callbacks, actions and attachments do not run during the call but at the next flush, those of the content first, in source order, also when the client selects another branch of a block, whose elements are new (hydrate only: tests hydration)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', 's1'], ['child', null], ['then', null]],
			scripts: [['root', 's1'], ['child', null], ['else', null]],
			ran: [
				['action', 'p action', 1],
				['attachment', 'p attachment', 1],
				['action', 'p action 2', 1],
				['attachment', 'b attachment', 2],
				['action', 'b action', 2],
				['onMount', 'child mount', null],
				['effect', 'child effect', null],
				['attachment', 'section attachment', 0],
				['action', 'section action', 0],
				['attachment', 'u attachment', 'new'],
				['onMount', 'else mount', null],
				['action', 'h4 action', 4],
				['effect', 'root effect', null],
				['onMount', 'root mount', null],
				['effect', 'root effect 2', null]
			],
			warnings: [],
			dom: [
				{
					el: 'section',
					old: 0,
					attrs: { title: 'server' },
					kids: [
						{ el: 'p', old: 1, attrs: {}, kids: ['server'] },
						{ el: 'b', old: 2, attrs: { title: 'server' }, kids: [] }
					]
				},
				{ el: 'u', old: 'new', attrs: {}, kids: [] },
				{ el: 'h4', old: 4, attrs: {}, kids: ['end'] }
			],
			after: []
		})
});
