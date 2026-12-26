import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.defined-no-setter","ce.data.is-attribute","ce.data.setter","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.untracked","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-02; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[],
				[
					{
						"baz": "0",
						"foobar": "p",
						"onbar": "0"
					},
					{}
				],
				[
					{
						"baz": "0",
						"data-x": "x",
						"foo": "0",
						"is": "x-f1907page02-b"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"baz": "0",
						"foobar": "p",
						"onbar": "0"
					},
					{}
				],
				[
					{
						"baz": "0",
						"data-x": "x",
						"foo": "0",
						"is": "x-f1907page02-b"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"baz": "[object Object]",
						"data-x": "[object Object]",
						"foobar": "p[object Object]",
						"onbar": "[object Object]"
					},
					{}
				],
				[
					{
						"baz": "0",
						"data-x": "x",
						"foo": "0",
						"is": "x-f1907page02-b"
					},
					{
						"baz": "o:1",
						"foo": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"baz": "[object Object]",
						"data-x": "false",
						"foobar": "pfalse",
						"onbar": "[object Object]"
					},
					{}
				],
				[
					{
						"baz": "0",
						"data-x": "x",
						"foo": "0",
						"is": "x-f1907page02-b"
					},
					{
						"baz": "o:2",
						"foo": "o:2"
					}
				]
			],
			[
				[],
				[
					{
						"baz": "b",
						"data-x": "7",
						"foobar": "p7",
						"onbar": "b"
					},
					{}
				],
				[
					{
						"baz": "b",
						"data-x": "x",
						"foo": "b",
						"is": "x-f1907page02-b"
					},
					{
						"baz": "o:2",
						"foo": "o:2"
					}
				]
			],
			[
				[],
				[
					{
						"baz": "false",
						"data-x": "b",
						"foobar": "pb",
						"onbar": "false"
					},
					{}
				],
				[
					{
						"baz": "false",
						"data-x": "x",
						"foo": "false",
						"is": "x-f1907page02-b"
					},
					{
						"baz": "o:2",
						"foo": "o:2"
					}
				]
			],
			[
				[],
				[
					{
						"baz": "a",
						"data-x": "() => 2",
						"foobar": "p() => 2",
						"onbar": "a"
					},
					{}
				],
				[
					{
						"baz": "a",
						"data-x": "x",
						"foo": "a",
						"is": "x-f1907page02-b"
					},
					{
						"baz": "o:2",
						"foo": "o:2"
					}
				]
			],
			[
				[],
				[
					{
						"data-x": "[object Object]",
						"foobar": "p[object Object]"
					},
					{}
				],
				[
					{
						"data-x": "x",
						"is": "x-f1907page02-b"
					},
					{
						"baz": "o:2",
						"foo": "o:2"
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
