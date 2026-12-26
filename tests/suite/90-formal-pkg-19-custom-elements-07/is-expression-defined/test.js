import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.is-attribute","ce.data.setter","ce.data.undefined-primitive"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario is-expression-defined; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[],
				[
					{
						"bar": "a",
						"foo": "a",
						"is": "x-f1907isexpressiondefined-none"
					},
					{}
				]
			],
			[
				[
					"foo=o:1"
				],
				[
					{
						"bar": "a",
						"foo": "a",
						"is": "x-f1907isexpressiondefined-none"
					},
					{
						"bar": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"bar": "5",
						"foo": "5",
						"is": "x-f1907isexpressiondefined-none"
					},
					{
						"bar": "o:1"
					}
				]
			],
			[
				[
					"foo=s:b"
				],
				[
					{
						"bar": "b",
						"foo": "5"
					},
					{
						"bar": "o:1"
					}
				]
			],
			[
				[
					"foo=o:2"
				],
				[
					{
						"bar": "[object Object]",
						"foo": "5"
					},
					{
						"bar": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"is": "x-f1907isexpressiondefined-other"
					},
					{
						"bar": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"bar": "true",
						"foo": "true",
						"is": "x-f1907isexpressiondefined-other"
					},
					{
						"bar": "o:1"
					}
				]
			],
			[
				[
					"foo=f:1"
				],
				[
					{
						"bar": "() => 1",
						"foo": "true"
					},
					{
						"bar": "o:1"
					}
				]
			],
			[
				[
					"foo=o:1"
				],
				[
					{
						"bar": "[object Object]",
						"foo": "true",
						"is": ""
					},
					{
						"bar": "o:1"
					}
				]
			],
			[
				[
					"foo=o:2"
				],
				[
					{
						"bar": "[object Object]",
						"foo": "true",
						"is": "x-f1907isexpressiondefined-none"
					},
					{
						"bar": "o:2"
					}
				]
			],
			[
				[
					"foo=s:c"
				],
				[
					{
						"bar": "c",
						"foo": "true",
						"is": ""
					},
					{
						"bar": "o:2"
					}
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
