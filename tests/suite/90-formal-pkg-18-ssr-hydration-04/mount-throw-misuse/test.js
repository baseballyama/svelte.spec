import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.throw', 'api.mount.throw-cleanup'],
	description: "When a component in a block raises a Svelte runtime error, mount throws that error; the target has the nodes that it had, and the listeners on the window, the document and the body, the effects and the intros of the failed instance do not run (client only: tests mount)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_descriptors_fixed',
	test: (ctx) =>
		runTest(ctx, {
		"method": "mount",
		"pre": "text<header>pre</header>",
		"post": "<nav>post</nav>last",
		"target": "output",
		"trailing": "",
		"insert": null,
		"anchor": true,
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
			"code": "state_descriptors_fixed"
		},
		"log": [
			"root",
			"child",
			"misuse"
		],
		"warnings": 0,
		"again": false,
		"dom": "text<header>pre</header><nav>post</nav>last",
		"events": [
			"other body",
			"other window"
		],
		"ran": [],
		"intros": [],
		"old": true
	})
});
