import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydrate.mismatch-async', 'hydrate.mismatch.warning'],
	description: "When an element is where the marker of a block must be, in content that is hydrated after an await, hydration_mismatch is emitted, that content is rendered again and updates, and the effects of the failed attempt are destroyed (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	isolate: true,
	runtimeWarnings: ['hydration_mismatch'],
	test: (ctx) =>
		runTest(ctx, {
		"method": "hydrate",
		"pre": "",
		"post": "",
		"target": "output",
		"trailing": "",
		"insert": [
			"i",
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
		"async": true
	}, {
		"log": [
			"root"
		],
		"warnings": 1,
		"again": false,
		"dom": "<p>a0</p><i>b0</i><b>a0</b><h4>end</h4>",
		"events": [
			"later window"
		],
		"ran": [
			"later"
		],
		"intros": [],
		"old": true,
		"after": [
			{
				"dom": "<p>a1</p><i>b0</i><b>a1</b><h4>end</h4>",
				"evals": 2
			},
			{
				"dom": "<p>a1</p><i>b1</i><b>a1</b><h4>end</h4>",
				"evals": 1
			},
			{
				"dom": "<p>a2</p><i>b1</i><b>a2</b><h4>end</h4>",
				"evals": 2
			}
		],
		"unmounted": {
			"dom": "",
			"events": []
		}
	})
});
