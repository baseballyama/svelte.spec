import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.text.repair', 'hydrate.mismatch.trailing'],
	description: "A text where the server rendered an empty text for an expression is the text of that expression, not a node after the content: it is claimed and repaired, without a warning (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"pre": "",
		"post": "",
		"target": "output",
		"trailing": "tail",
		"insert": null,
		"anchor": false,
		"sets": [
			[
				"a",
				"a1"
			],
			[
				"b",
				"b1"
			],
			[
				"a",
				"a2"
			]
		],
		"async": false
	}, {
		"log": [
			"root"
		],
		"warnings": 0,
		"again": false,
		"dom": "client",
		"events": [],
		"ran": [],
		"intros": [],
		"old": true,
		"after": [
			{
				"dom": "client",
				"evals": 0
			},
			{
				"dom": "client",
				"evals": 0
			},
			{
				"dom": "client",
				"evals": 0
			}
		],
		"unmounted": {
			"dom": "",
			"events": []
		}
	})
});
