import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.case","ce.data.defined-no-setter","ce.data.is-attribute","ce.data.setter","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-10; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"attr baz=true",
					"ONbar=s:x",
					"Bar=n",
					"attr foobar=x"
				],
				[
					{
						"baz": "true",
						"onbar": "7"
					},
					{}
				],
				[
					{
						"foobar": "x",
						"is": "x-f1907page10-b"
					},
					{}
				],
				[
					{
						"bar": "7"
					},
					{}
				]
			],
			[
				[
					"Bar=b:true"
				],
				[
					{
						"baz": "true",
						"onbar": "a"
					},
					{}
				],
				[
					{
						"foobar": "x",
						"is": "x-f1907page10-b"
					},
					{}
				],
				[
					{
						"bar": "a",
						"onbar": "true"
					},
					{}
				]
			],
			[
				[
					"Bar=o:1"
				],
				[
					{
						"baz": "true",
						"onbar": "false"
					},
					{}
				],
				[
					{
						"foobar": "x",
						"is": "x-f1907page10-b"
					},
					{}
				],
				[
					{
						"bar": "false",
						"onbar": "true"
					},
					{
						"ONbar": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"baz": "true",
						"onbar": "false"
					},
					{}
				],
				[
					{
						"foobar": "x",
						"is": "x-f1907page10-b"
					},
					{}
				],
				[
					{
						"bar": "false",
						"onbar": "true"
					},
					{
						"ONbar": "o:1"
					}
				]
			],
			[
				[
					"Bar=f:2"
				],
				[
					{
						"baz": "true",
						"onbar": "1,2"
					},
					{}
				],
				[
					{
						"foobar": "x",
						"is": "x-f1907page10-b"
					},
					{}
				],
				[
					{
						"bar": "1,2",
						"onbar": "() => 2"
					},
					{
						"ONbar": "o:1"
					}
				]
			],
			[
				[
					"Bar=n"
				],
				[
					{
						"baz": "true",
						"onbar": "0"
					},
					{}
				],
				[
					{
						"foobar": "x",
						"is": "x-f1907page10-b"
					},
					{}
				],
				[
					{
						"bar": "0"
					},
					{
						"ONbar": "o:1"
					}
				]
			],
			[
				[
					"Bar=f:1"
				],
				[
					{
						"baz": "true",
						"onbar": "false"
					},
					{}
				],
				[
					{
						"foobar": "x",
						"is": "x-f1907page10-b"
					},
					{}
				],
				[
					{
						"bar": "false",
						"onbar": "() => 1"
					},
					{
						"ONbar": "o:1"
					}
				]
			],
			[
				[
					"Bar=a:1:1,2"
				],
				[
					{
						"baz": "true",
						"onbar": "1,2"
					},
					{}
				],
				[
					{
						"foobar": "x",
						"is": "x-f1907page10-b"
					},
					{}
				],
				[
					{
						"bar": "1,2",
						"onbar": "1,2"
					},
					{
						"ONbar": "o:1"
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
