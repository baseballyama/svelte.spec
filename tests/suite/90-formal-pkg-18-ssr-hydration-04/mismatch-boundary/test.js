import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'hydrate.mismatch.warning', 'api.hydrate.recover-cleanup', 'api.hydrate.recover-intro'],
	description: "When an element is where the marker of a block must be, inside an error boundary, which does not handle a mismatch, hydrate emits hydration_mismatch, then the old children of the target are removed, and the component is mounted once: its handlers, effects and texts run once each (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"intro": true,
		"pre": "",
		"post": "",
		"target": "output",
		"trailing": "",
		"insert": [
			"dfn",
			"<del></del>"
		],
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
			"child",
			"root",
			"child"
		],
		"warnings": 1,
		"again": true,
		"dom": "<p>second</p><b>a0 b0</b><i>a0</i><u>inner</u><dfn>b0</dfn><u>u</u><h4>end</h4>",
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
				"dom": "<p>second</p><b>a1 b0</b><i>a1</i><u>inner</u><dfn>b0</dfn><u>u</u><h4>end</h4>",
				"evals": 3
			},
			{
				"dom": "<p>second</p><b>a1 b1</b><i>a1</i><u>inner</u><dfn>b1</dfn><u>u</u><h4>end</h4>",
				"evals": 2
			},
			{
				"dom": "<p>second</p><b>a2 b1</b><i>a2</i><u>inner</u><dfn>b1</dfn><u>u</u><h4>end</h4>",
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
