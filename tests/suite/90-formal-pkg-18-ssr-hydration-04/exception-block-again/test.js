import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.user-exception'],
	description: "When a component in a block throws during hydration and again in the mount, hydrate throws the exception of the mount; nothing of the component is left (hydrate only: tests hydrate failures)",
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
			"boom",
			"root",
			"child",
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
