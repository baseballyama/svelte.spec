import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.no-output', 'api.hydrate.recover-intro', 'api.hydrate.recover-cleanup'],
	description: "When the target has only HTML that was not produced by server rendering, the old children of the target are removed, and the component is mounted once: its handlers, effects and texts run once each, and its intros play (intro: true) (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"intro": true,
		"pre": "text<!--note--><p>old</p>",
		"post": "",
		"target": "none",
		"trailing": "",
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
			"root",
			"child"
		],
		"warnings": 0,
		"again": false,
		"dom": "<p>first</p><b>a0 b0</b><i>a0</i><u>inner</u><h4>end</h4>",
		"events": [
			"other body",
			"body",
			"inner body",
			"document",
			"other window",
			"window",
			"child window"
		],
		"ran": [
			"child",
			"inner",
			"root"
		],
		"intros": [
			"b",
			"h4",
			"u"
		],
		"old": false,
		"after": [
			{
				"dom": "<p>first</p><b>a1 b0</b><i>a1</i><u>inner</u><h4>end</h4>",
				"evals": 3
			},
			{
				"dom": "<p>first</p><b>a1 b1</b><i>a1</i><u>inner</u><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<p>first</p><b>a2 b1</b><i>a2</i><u>inner</u><h4>end</h4>",
				"evals": 3
			}
		],
		"unmounted": {
			"dom": "",
			"events": [
				"other body",
				"other window"
			]
		}
	})
});
