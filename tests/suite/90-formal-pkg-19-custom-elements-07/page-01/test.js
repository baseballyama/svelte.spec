import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.defined-no-setter","ce.data.event-attribute","ce.data.is-attribute","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-01; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[],
				[
					{
						"bar": "7",
						"foo": "7"
					},
					{}
				],
				[
					{
						"bar": "7",
						"is": "x-f1907page01-b",
						"onbar": "p7"
					},
					{}
				],
				[
					{},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "() => 2",
						"foo": "() => 2"
					},
					{}
				],
				[
					{
						"bar": "() => 2",
						"is": "x-f1907page01-b",
						"onbar": "p() => 2"
					},
					{}
				],
				[
					{},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "7",
						"foo": "7"
					},
					{}
				],
				[
					{
						"bar": "7",
						"is": "x-f1907page01-b",
						"onbar": "p7"
					},
					{}
				],
				[
					{
						"bar": "() => 2",
						"data-x": "() => 2"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "7",
						"foo": "7"
					},
					{}
				],
				[
					{
						"bar": "7",
						"is": "x-f1907page01-b",
						"onbar": "p7"
					},
					{}
				],
				[
					{
						"bar": "() => 2",
						"data-x": "() => 2"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "1,2",
						"foo": "1,2"
					},
					{}
				],
				[
					{
						"bar": "7",
						"is": "x-f1907page01-b",
						"onbar": "p1,2"
					},
					{
						"Bar": "a:1:1,2"
					}
				],
				[
					{
						"bar": "a",
						"data-x": "a"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "false",
						"foo": "false"
					},
					{}
				],
				[
					{
						"bar": "false",
						"is": "x-f1907page01-b",
						"onbar": "pfalse"
					},
					{
						"Bar": "a:1:1,2"
					}
				],
				[
					{
						"bar": "b",
						"data-x": "b"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "false",
						"foo": "false"
					},
					{}
				],
				[
					{
						"bar": "false",
						"is": "x-f1907page01-b",
						"onbar": "pfalse"
					},
					{
						"Bar": "a:1:1,2"
					}
				],
				[
					{
						"bar": "b",
						"data-x": "b"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "false",
						"foo": "false"
					},
					{}
				],
				[
					{
						"bar": "false",
						"is": "x-f1907page01-b",
						"onbar": "pfalse"
					},
					{
						"Bar": "a:1:1,2"
					}
				],
				[
					{
						"bar": "b",
						"data-x": "b"
					},
					{
						"Bar": "o:1",
						"data-x": "o:1"
					}
				]
			],
			[
				[],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907page01-b",
						"onbar": "p"
					},
					{
						"Bar": "a:1:1,2"
					}
				],
				[
					{},
					{
						"Bar": "o:1",
						"data-x": "o:1"
					}
				]
			],
			[
				[
					"call h2"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907page01-b",
						"onbar": "p"
					},
					{
						"Bar": "a:1:1,2"
					}
				],
				[
					{},
					{
						"Bar": "o:1",
						"data-x": "o:1"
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
