import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.case","ce.data.defined-no-setter","ce.data.event-attribute","ce.data.is-attribute","ce.data.setter","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.untracked","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-06; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"fooBar=o:2",
					"fooBar=b:false",
					"Bar=o:2"
				],
				[
					{
						"foobar": "() => 1"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foobar": "() => 1",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "() => 1"
					},
					{}
				]
			],
			[
				[
					"fooBar=i:7",
					"fooBar=b:false",
					"Bar=i:7"
				],
				[
					{
						"baz": "7",
						"foobar": "() => 2",
						"onbar": "7"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foo": "7",
						"foobar": "() => 2",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "() => 2"
					},
					{}
				]
			],
			[
				[
					"fooBar=b:false",
					"fooBar=b:false",
					"Bar=b:false"
				],
				[
					{
						"baz": "false",
						"foobar": "false",
						"onbar": "false"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foo": "false",
						"foobar": "false",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "false"
					},
					{}
				]
			],
			[
				[
					"fooBar=i:0",
					"fooBar=b:false",
					"Bar=i:0"
				],
				[
					{
						"baz": "0",
						"foobar": "",
						"onbar": "0"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foo": "0",
						"foobar": "",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": ""
					},
					{}
				]
			],
			[
				[],
				[
					{
						"baz": "0",
						"foobar": "",
						"onbar": "0"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foo": "0",
						"foobar": "",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": ""
					},
					{}
				]
			],
			[
				[
					"fooBar=s:a",
					"fooBar=b:false",
					"fooBar=s:a",
					"fooBar=u",
					"fooBar=b:false",
					"Bar=u"
				],
				[
					{
						"foobar": ""
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foobar": "a",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "a"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"foobar": ""
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foobar": "a",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "a"
					},
					{}
				]
			],
			[
				[
					"fooBar=o:1",
					"fooBar=b:false",
					"fooBar=o:1",
					"fooBar=o:1",
					"fooBar=b:false",
					"Bar=o:1"
				],
				[
					{
						"baz": "[object Object]",
						"foobar": "",
						"onbar": "[object Object]"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foo": "[object Object]",
						"foobar": "[object Object]",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "[object Object]"
					},
					{}
				]
			],
			[
				[
					"fooBar=b:false",
					"fooBar=b:false",
					"fooBar=b:false",
					"fooBar=s:a",
					"fooBar=b:false",
					"Bar=s:a"
				],
				[
					{
						"baz": "a",
						"foobar": "",
						"onbar": "a"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foo": "a",
						"foobar": "false",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "false"
					},
					{}
				]
			],
			[
				[
					"call h0"
				],
				[
					{
						"baz": "a",
						"foobar": "",
						"onbar": "a"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foo": "a",
						"foobar": "false",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "false"
					},
					{}
				]
			],
			[
				[
					"call h1"
				],
				[
					{
						"baz": "a",
						"foobar": "",
						"onbar": "a"
					},
					{
						"ONbar": "o:2",
						"baz": "o:2"
					}
				],
				[
					{
						"foo": "a",
						"foobar": "false",
						"is": "x-f1907page06-b"
					},
					{
						"foo": "o:2"
					}
				],
				[
					{
						"data-x": "false"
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
