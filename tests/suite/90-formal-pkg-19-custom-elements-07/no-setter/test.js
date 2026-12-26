import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.defined-no-setter","ce.data.case","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario no-setter; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[],
				[
					{
						"lit": "Y",
						"m": "true"
					},
					{}
				]
			],
			[
				[
					"attr foobar=a",
					"attr ro=a"
				],
				[
					{
						"foobar": "a",
						"id": "a",
						"innerhtml": "a",
						"lit": "Y",
						"m": "true",
						"ro": "a"
					},
					{}
				]
			],
			[
				[
					"attr foobar=[object Object]",
					"attr ro=[object Object]"
				],
				[
					{
						"foobar": "[object Object]",
						"id": "[object Object]",
						"innerhtml": "[object Object]",
						"lit": "Y",
						"m": "true",
						"ro": "[object Object]"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"foobar": "[object Object]",
						"id": "[object Object]",
						"innerhtml": "[object Object]",
						"lit": "Y",
						"m": "true",
						"ro": "[object Object]"
					},
					{}
				]
			],
			[
				[
					"attr foobar=() => 1",
					"attr ro=() => 1"
				],
				[
					{
						"foobar": "() => 1",
						"id": "() => 1",
						"innerhtml": "() => 1",
						"lit": "Y",
						"m": "true",
						"ro": "() => 1"
					},
					{}
				]
			],
			[
				[
					"attr foobar=null",
					"attr ro=null"
				],
				[
					{
						"lit": "Y",
						"m": "true"
					},
					{}
				]
			],
			[
				[
					"attr foobar=5",
					"attr ro=5"
				],
				[
					{
						"foobar": "5",
						"id": "5",
						"innerhtml": "5",
						"lit": "Y",
						"m": "true",
						"ro": "5"
					},
					{}
				]
			],
			[
				[
					"attr foobar=null",
					"attr ro=null"
				],
				[
					{
						"lit": "Y",
						"m": "true"
					},
					{}
				]
			],
			[
				[
					"attr foobar=false",
					"attr ro=false"
				],
				[
					{
						"foobar": "false",
						"id": "false",
						"innerhtml": "false",
						"lit": "Y",
						"m": "true",
						"ro": "false"
					},
					{}
				]
			],
			[
				[
					"attr foobar=1,2",
					"attr ro=1,2"
				],
				[
					{
						"foobar": "1,2",
						"id": "1,2",
						"innerhtml": "1,2",
						"lit": "Y",
						"m": "true",
						"ro": "1,2"
					},
					{}
				]
			],
			[
				[
					"attr foobar=",
					"attr ro="
				],
				[
					{
						"foobar": "",
						"id": "",
						"innerhtml": "",
						"lit": "Y",
						"m": "true",
						"ro": ""
					},
					{}
				]
			]
		];
		const els = [...target.children];
		const state = () => [
			logs.splice(0),
			...els.map((el) => [
				Object.fromEntries([...el.attributes].map((a) => [a.name, a.value])),
				Object.fromEntries(
					Object.entries(Object.getOwnPropertyDescriptors(el)).filter(([n, d]) => 'value' in d && !n.startsWith('__')).map(([n, d]) => [n, instance.code(d.value)])
				)
			])
		];
		assert.deepEqual(state(), expected[0], 'after the mount');
		for (const [i, step] of instance.steps.entries()) {
			step(els);
			flushSync();
			assert.deepEqual(state(), expected[i + 1], 'after step ' + i);
		}
	}
});
