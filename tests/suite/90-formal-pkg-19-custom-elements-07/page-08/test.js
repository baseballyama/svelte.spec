import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.case","ce.data.defined-no-setter","ce.data.event-attribute","ce.data.is-attribute","ce.data.setter","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.untracked","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-08; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[],
				[
					{
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foobar": "7",
						"is": "x-f1907page08-b"
					},
					{}
				],
				[
					{
						"baz": "true",
						"foo": "true"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foobar": "a",
						"is": "x-f1907page08-b"
					},
					{}
				],
				[
					{
						"baz": "true",
						"foo": "true"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"baz": "7",
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foo": "7",
						"foobar": "0",
						"is": "x-f1907page08-b"
					},
					{}
				],
				[
					{
						"baz": "true",
						"foo": "true",
						"foobar": "7"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"baz": "7",
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foo": "7",
						"foobar": "0",
						"is": "x-f1907page08-b"
					},
					{}
				],
				[
					{
						"baz": "true",
						"foo": "true",
						"foobar": "7"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"baz": "[object Object]",
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foo": "7",
						"foobar": "() => 1",
						"is": "x-f1907page08-b"
					},
					{
						"foo": "o:1"
					}
				],
				[
					{
						"baz": "true",
						"foo": "true",
						"foobar": "7"
					},
					{
						"fooBar": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"baz": "7",
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foo": "7",
						"is": "x-f1907page08-b"
					},
					{
						"foo": "o:1"
					}
				],
				[
					{
						"baz": "true",
						"foo": "true",
						"foobar": "7"
					},
					{
						"fooBar": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"baz": "1,2",
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foo": "7",
						"is": "x-f1907page08-b"
					},
					{
						"foo": "a:1:1,2",
						"fooBar": "o:1"
					}
				],
				[
					{
						"baz": "true",
						"foo": "true",
						"foobar": "7"
					},
					{
						"fooBar": "a:1:1,2"
					}
				]
			],
			[
				[],
				[
					{
						"baz": "true",
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foo": "true",
						"foobar": "0",
						"is": "x-f1907page08-b"
					},
					{
						"foo": "a:1:1,2",
						"fooBar": "o:1"
					}
				],
				[
					{
						"baz": "true",
						"foo": "true",
						"foobar": "true"
					},
					{
						"fooBar": "a:1:1,2"
					}
				]
			],
			[
				[
					"call h0"
				],
				[
					{
						"baz": "true",
						"data-x": "true"
					},
					{}
				],
				[
					{
						"foo": "true",
						"foobar": "0",
						"is": "x-f1907page08-b"
					},
					{
						"foo": "a:1:1,2",
						"fooBar": "o:1"
					}
				],
				[
					{
						"baz": "true",
						"foo": "true",
						"foobar": "true"
					},
					{
						"fooBar": "a:1:1,2"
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
