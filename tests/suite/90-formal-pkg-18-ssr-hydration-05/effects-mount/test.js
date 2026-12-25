import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.effects'],
	description: "After mount, effects, onMount callbacks, actions and attachments do not run during the call but at the next flush, those of the content first, in source order: the same order as after hydrate (hydrate only: the order is that of effects-hydrate)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, { method: 'mount', cut: 0, sets: [] }, {
			server: [['root', 's1'], ['child', null], ['then', null]],
			scripts: [['root', 'new'], ['child', null], ['then', null]],
			ran: [
				['action', 'p action', 'new'],
				['attachment', 'p attachment', 'new'],
				['action', 'p action 2', 'new'],
				['attachment', 'b attachment', 'new'],
				['action', 'b action', 'new'],
				['onMount', 'child mount', null],
				['effect', 'child effect', null],
				['attachment', 'section attachment', 'new'],
				['action', 'section action', 'new'],
				['action', 'i action', 'new'],
				['effect', 'then effect', null],
				['action', 'h4 action', 'new'],
				['effect', 'root effect', null],
				['onMount', 'root mount', null],
				['effect', 'root effect 2', null]
			],
			warnings: [],
			dom: [
				{
					el: 'section',
					old: 'new',
					attrs: { title: 'client' },
					kids: [
						{ el: 'p', old: 'new', attrs: {}, kids: ['client'] },
						{ el: 'b', old: 'new', attrs: { title: 'server' }, kids: [] }
					]
				},
				{ el: 'i', old: 'new', attrs: {}, kids: [] },
				{ el: 'h4', old: 'new', attrs: {}, kids: ['end'] }
			],
			after: []
		})
});
