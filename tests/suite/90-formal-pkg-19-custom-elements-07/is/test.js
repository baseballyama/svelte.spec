import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.is-attribute","ce.data.setter","ce.data.undefined-object","ce.data.undefined-primitive"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario is; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"labEl=o:1",
					"labEl=o:1"
				],
				[
					{
						"is": "x-f1907is-b",
						"other": "[object Object]"
					},
					{}
				],
				[
					{
						"is": "x-f1907is-c"
					},
					{
						"labEl": "o:1",
						"other": "o:1"
					}
				],
				[
					{
						"is": "plain"
					},
					{
						"labEl": "o:1"
					}
				],
				[
					{
						"is": "",
						"other": "[object Object]"
					},
					{}
				]
			],
			[
				[
					"labEl=s:a",
					"labEl=s:a"
				],
				[
					{
						"is": "x-f1907is-b",
						"other": "a"
					},
					{}
				],
				[
					{
						"is": "x-f1907is-c",
						"label": "a",
						"other": "a"
					},
					{
						"labEl": "o:1",
						"other": "o:1"
					}
				],
				[
					{
						"is": "plain",
						"label": "a"
					},
					{
						"labEl": "o:1"
					}
				],
				[
					{
						"is": "",
						"other": "a"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"is": "x-f1907is-b",
						"other": "a"
					},
					{}
				],
				[
					{
						"is": "x-f1907is-c",
						"label": "a",
						"other": "a"
					},
					{
						"labEl": "o:1",
						"other": "o:1"
					}
				],
				[
					{
						"is": "plain",
						"label": "a"
					},
					{
						"labEl": "o:1"
					}
				],
				[
					{
						"is": "",
						"other": "a"
					},
					{}
				]
			],
			[
				[
					"labEl=s:b",
					"labEl=s:b"
				],
				[
					{
						"is": "x-f1907is-b",
						"other": "b"
					},
					{}
				],
				[
					{
						"is": "x-f1907is-c",
						"label": "a",
						"other": "b"
					},
					{
						"labEl": "s:b",
						"other": "o:1"
					}
				],
				[
					{
						"is": "plain",
						"label": "b"
					},
					{
						"labEl": "o:1"
					}
				],
				[
					{
						"is": "",
						"other": "b"
					},
					{}
				]
			],
			[
				[
					"labEl=f:1",
					"labEl=f:1"
				],
				[
					{
						"is": "x-f1907is-b",
						"other": "() => 1"
					},
					{}
				],
				[
					{
						"is": "x-f1907is-c",
						"label": "a",
						"other": "() => 1"
					},
					{
						"labEl": "f:1",
						"other": "o:1"
					}
				],
				[
					{
						"is": "plain",
						"label": "() => 1"
					},
					{
						"labEl": "o:1"
					}
				],
				[
					{
						"is": "",
						"other": "() => 1"
					},
					{}
				]
			],
			[
				[
					"labEl=n",
					"labEl=n"
				],
				[
					{
						"is": "x-f1907is-b"
					},
					{}
				],
				[
					{
						"is": "x-f1907is-c",
						"label": "a"
					},
					{
						"labEl": "n",
						"other": "o:1"
					}
				],
				[
					{
						"is": "plain"
					},
					{
						"labEl": "o:1"
					}
				],
				[
					{
						"is": ""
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
