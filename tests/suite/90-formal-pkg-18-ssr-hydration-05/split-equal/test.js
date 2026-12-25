import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.text.split'],
	description: "A text of an expression tag that is split into two Text nodes is hydrated as one, without a mismatch, and a later change replaces the whole text (hydrate only: splits the server-rendered Text nodes with splitText, as browsers do when parsing)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 65536, sets: [{ a: 'short' }, { a: 'y'.repeat(100) }] }, {
			server: [['root', null]],
			scripts: [['root', null]],
			ran: [],
			warnings: [],
			dom: [
				{ el: 'p', old: 0, attrs: {}, kids: ['x'.repeat(65536) + 'end'] },
				{ el: 'b', old: 1, attrs: {}, kids: ['b'] }
			],
			after: [
				[
					{ el: 'p', old: 0, attrs: {}, kids: ['short'] },
					{ el: 'b', old: 1, attrs: {}, kids: ['b'] }
				],
				[
					{ el: 'p', old: 0, attrs: {}, kids: ['y'.repeat(100)] },
					{ el: 'b', old: 1, attrs: {}, kids: ['b'] }
				]
			]
		})
});
