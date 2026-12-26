import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.defined-no-setter","ce.data.is-attribute","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-04; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"attr baz=x",
					"attr foobar=() => 1"
				],
				[
					{
						"baz": "x"
					},
					{}
				],
				[
					{
						"bar": "true",
						"foobar": "() => 1",
						"is": "x-f1907page04-b"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"baz": "x"
					},
					{}
				],
				[
					{
						"bar": "true",
						"foobar": "() => 1",
						"is": "x-f1907page04-b"
					},
					{}
				]
			],
			[
				[
					"attr foobar=null"
				],
				[
					{
						"baz": "x"
					},
					{}
				],
				[
					{
						"bar": "true",
						"is": "x-f1907page04-b"
					},
					{}
				]
			],
			[
				[
					"attr foobar=0"
				],
				[
					{
						"baz": "x"
					},
					{}
				],
				[
					{
						"bar": "true",
						"foobar": "0",
						"is": "x-f1907page04-b"
					},
					{}
				]
			],
			[
				[
					"attr foobar=[object Object]"
				],
				[
					{
						"baz": "x"
					},
					{}
				],
				[
					{
						"bar": "true",
						"foobar": "[object Object]",
						"is": "x-f1907page04-b"
					},
					{}
				]
			],
			[
				[
					"attr foobar=false"
				],
				[
					{
						"baz": "x"
					},
					{}
				],
				[
					{
						"bar": "true",
						"foobar": "false",
						"is": "x-f1907page04-b"
					},
					{}
				]
			],
			[
				[
					"attr foobar=() => 2"
				],
				[
					{
						"baz": "x"
					},
					{}
				],
				[
					{
						"bar": "true",
						"foobar": "() => 2",
						"is": "x-f1907page04-b"
					},
					{}
				]
			],
			[
				[
					"attr foobar=7"
				],
				[
					{
						"baz": "x"
					},
					{}
				],
				[
					{
						"bar": "true",
						"foobar": "7",
						"is": "x-f1907page04-b"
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
