import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.mount.throw', 'api.mount.throw-cleanup', 'svelte-boundary.able'],
	description: "When an error boundary handles the exception, mount does not throw: the listeners of the content of the boundary are removed, the others stay (client only: tests mount)",
	kind: 'runtime',
	modes: ['client'],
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
		"log": [
			"root",
			"child",
			"boom"
		],
		"warnings": 0,
		"again": false,
		"dom": "<header>pre</header><nav>post</nav><p>first</p><b>a0 b0</b><i>a0</i><u>inner</u><em>failed</em><h4>end</h4>",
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
				"dom": "<header>pre</header><nav>post</nav><p>first</p><b>a1 b0</b><i>a1</i><u>inner</u><em>failed</em><h4>end</h4>",
				"evals": 3
			},
			{
				"dom": "<header>pre</header><nav>post</nav><p>first</p><b>a1 b1</b><i>a1</i><u>inner</u><em>failed</em><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<header>pre</header><nav>post</nav><p>first</p><b>a2 b1</b><i>a2</i><u>inner</u><em>failed</em><h4>end</h4>",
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
