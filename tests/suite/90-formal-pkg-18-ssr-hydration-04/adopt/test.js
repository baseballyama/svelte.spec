import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.surrounding', 'hydrate.mismatch.trailing'],
	description: "Without nodes after the content, the same component is hydrated once, without a warning, and the nodes around the server output are kept (hydrate only)",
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
			"child"
		],
		"warnings": 0,
		"again": false,
		"dom": "<header>pre</header><p>first</p><b>a0 b0</b><i>a0</i><u>inner</u><h4>end</h4><nav>post</nav>",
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
		"old": true,
		"after": [
			{
				"dom": "<header>pre</header><p>first</p><b>a1 b0</b><i>a1</i><u>inner</u><h4>end</h4><nav>post</nav>",
				"evals": 3
			},
			{
				"dom": "<header>pre</header><p>first</p><b>a1 b1</b><i>a1</i><u>inner</u><h4>end</h4><nav>post</nav>",
				"evals": 1
			},
			{
				"dom": "<header>pre</header><p>first</p><b>a2 b1</b><i>a2</i><u>inner</u><h4>end</h4><nav>post</nav>",
				"evals": 3
			}
		],
		"unmounted": {
			"dom": "<header>pre</header><nav>post</nav>",
			"events": [
				"other body",
				"other window"
			]
		}
	})
});
