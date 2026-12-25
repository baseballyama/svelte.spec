import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'hydrate.mismatch.warning', 'api.hydrate.recover-cleanup', 'hydrate.mismatch.trailing', 'api.hydrate.recover-intro'],
	description: "When a comment and other nodes follow the content inside the server output, with nodes around it, hydrate emits hydration_mismatch, then the old children of the target are removed, and the component is mounted once: its handlers, effects and texts run once each (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"intro": false,
		"pre": "<header>pre</header>",
		"post": "<nav>post</nav>",
		"target": "output",
		"trailing": "<!--note-->tail<del></del>",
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
			"child",
			"root",
			"child"
		],
		"warnings": 1,
		"again": true,
		"dom": "<p>second</p><b>a0 b0</b><i>a0</i><u>inner</u><h4>end</h4>",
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
		"intros": [],
		"old": false,
		"after": [
			{
				"dom": "<p>second</p><b>a1 b0</b><i>a1</i><u>inner</u><h4>end</h4>",
				"evals": 3
			},
			{
				"dom": "<p>second</p><b>a1 b1</b><i>a1</i><u>inner</u><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<p>second</p><b>a2 b1</b><i>a2</i><u>inner</u><h4>end</h4>",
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
