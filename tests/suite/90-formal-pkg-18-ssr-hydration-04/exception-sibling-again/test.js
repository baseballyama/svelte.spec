import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.user-exception'],
	description: "When a component throws after the content of a boundary, whose exception the boundary handled, during hydration and again in the mount, hydrate throws the exception of the mount; nothing of the component is left (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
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
		"error": {
			"user": "boom"
		},
		"log": [
			"root",
			"child",
			"handled",
			"boom",
			"root",
			"child",
			"handled",
			"boom"
		],
		"warnings": 0,
		"again": false,
		"dom": "",
		"events": [
			"other body",
			"other window"
		],
		"ran": [],
		"intros": [],
		"old": false
	})
});
