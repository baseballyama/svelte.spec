import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.text.split', 'hydrate.text.repair'],
	description: "Texts that are split into three Text nodes, next to elements and in a component and a block, are hydrated as one text each, with the client values (hydrate only: splits the server-rendered Text nodes with splitText, as browsers do when parsing)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 65536, sets: [{ a: 'a1', c: 'c1' }] }, {
			server: [['root', null], ['c', 's1']],
			scripts: [['root', null], ['c', 's1']],
			ran: [],
			warnings: [],
			dom: [
				{
					el: 'div',
					old: 0,
					attrs: {},
					kids: [
						{ el: 'i', old: 1, attrs: {}, kids: ['i'] },
						'y'.repeat(70000),
						{ el: 'b', old: 2, attrs: {}, kids: ['client'] },
						'z'.repeat(131072) + 'server'
					]
				},
				'y'.repeat(70000),
				{ el: 'u', old: 3, attrs: {}, kids: ['s1'] },
				'z'.repeat(131072) + 'server'
			],
			after: [
				[
					{
						el: 'div',
						old: 0,
						attrs: {},
						kids: [
							{ el: 'i', old: 1, attrs: {}, kids: ['i'] },
							'a1',
							{ el: 'b', old: 2, attrs: {}, kids: ['client'] },
							'c1'
						]
					},
					'a1',
					{ el: 'u', old: 3, attrs: {}, kids: ['s1'] },
					'c1'
				]
			]
		})
});
