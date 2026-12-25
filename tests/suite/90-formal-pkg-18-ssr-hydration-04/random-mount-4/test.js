import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.throw', 'api.mount.throw-cleanup'],
	description: "A random component tree: mount throws and leaves nothing of it (client only: tests mount)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test: (ctx) =>
		runTest(ctx, {
		"method": "mount",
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
			"boom"
		],
		"warnings": 0,
		"again": false,
		"dom": "<header>pre</header><nav>post</nav>",
		"events": [
			"other body",
			"other window"
		],
		"ran": [],
		"intros": [],
		"old": true
	})
});
