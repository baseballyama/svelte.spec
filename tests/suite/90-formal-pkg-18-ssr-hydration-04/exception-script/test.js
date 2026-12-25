import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.user-exception', 'api.hydrate.recover-cleanup', 'api.hydrate.recover-intro'],
	description: "When the root script throws during hydration only, the old children of the target are removed, and the component is mounted once: its handlers, effects and texts run once each (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"intro": true,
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
			"root"
		],
		"warnings": 0,
		"again": true,
		"dom": "<p>a0</p>",
		"events": [
			"other body",
			"other window",
			"window"
		],
		"ran": [],
		"intros": [
			"p"
		],
		"old": false,
		"after": [
			{
				"dom": "<p>a1</p>",
				"evals": 2
			},
			{
				"dom": "<p>a1</p>",
				"evals": 0
			},
			{
				"dom": "<p>a2</p>",
				"evals": 2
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
