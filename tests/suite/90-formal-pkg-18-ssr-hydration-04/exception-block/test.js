import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.user-exception', 'api.hydrate.recover-cleanup', 'api.hydrate.recover-intro'],
	description: "When a component in a block throws during hydration only, the old children of the target are removed, and the component is mounted once: its handlers, effects and texts run once each (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"pre": "<header>pre</header>",
		"post": "<nav>post</nav>",
		"target": "output",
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
			"child",
			"boom",
			"root",
			"child",
			"boom"
		],
		"warnings": 0,
		"again": true,
		"dom": "<p>second</p><b>a0 b0</b><i>a0</i><u>inner</u><s>never</s><h4>end</h4>",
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
				"dom": "<p>second</p><b>a1 b0</b><i>a1</i><u>inner</u><s>never</s><h4>end</h4>",
				"evals": 3
			},
			{
				"dom": "<p>second</p><b>a1 b1</b><i>a1</i><u>inner</u><s>never</s><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<p>second</p><b>a2 b1</b><i>a2</i><u>inner</u><s>never</s><h4>end</h4>",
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
