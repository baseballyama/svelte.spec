import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.defined-no-setter","ce.data.is-attribute","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-07; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[],
				[
					{},
					{
						"data-x": "o:1"
					}
				],
				[
					{
						"baz": "0",
						"is": "x-f1907page07-b",
						"onbar": "0"
					},
					{}
				]
			],
			[
				[],
				[
					{},
					{
						"data-x": "a:1:1,2"
					}
				],
				[
					{
						"baz": "7",
						"is": "x-f1907page07-b",
						"onbar": "7"
					},
					{}
				]
			],
			[
				[],
				[
					{},
					{
						"data-x": "a:1:1,2"
					}
				],
				[
					{
						"baz": "7",
						"is": "x-f1907page07-b",
						"onbar": "7"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"data-x": "[object Object]"
					},
					{
						"data-x": "a:1:1,2"
					}
				],
				[
					{
						"baz": "7",
						"is": "x-f1907page07-b",
						"onbar": "7"
					},
					{
						"ONbar": "a:1:1,2",
						"baz": "a:1:1,2"
					}
				]
			],
			[
				[],
				[
					{
						"data-x": "[object Object]"
					},
					{
						"data-x": "a:1:1,2"
					}
				],
				[
					{
						"baz": "7",
						"is": "x-f1907page07-b",
						"onbar": "7"
					},
					{
						"ONbar": "a:1:1,2",
						"baz": "a:1:1,2"
					}
				]
			],
			[
				[],
				[
					{
						"data-x": "[object Object]"
					},
					{
						"data-x": "a:1:1,2"
					}
				],
				[
					{
						"baz": "[object Object]",
						"is": "x-f1907page07-b",
						"onbar": "[object Object]"
					},
					{
						"ONbar": "a:1:1,2",
						"baz": "a:1:1,2"
					}
				]
			],
			[
				[],
				[
					{
						"data-x": "1,2"
					},
					{
						"data-x": "a:1:1,2"
					}
				],
				[
					{
						"baz": "7",
						"is": "x-f1907page07-b",
						"onbar": "7"
					},
					{
						"ONbar": "a:1:1,2",
						"baz": "a:1:1,2"
					}
				]
			],
			[
				[],
				[
					{
						"data-x": "a"
					},
					{
						"data-x": "a:1:1,2"
					}
				],
				[
					{
						"baz": "1,2",
						"is": "x-f1907page07-b",
						"onbar": "1,2"
					},
					{
						"ONbar": "a:1:1,2",
						"baz": "a:1:1,2"
					}
				]
			],
			[
				[],
				[
					{
						"data-x": "7"
					},
					{
						"data-x": "a:1:1,2"
					}
				],
				[
					{
						"baz": "b",
						"is": "x-f1907page07-b",
						"onbar": "b"
					},
					{
						"ONbar": "a:1:1,2",
						"baz": "a:1:1,2"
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
