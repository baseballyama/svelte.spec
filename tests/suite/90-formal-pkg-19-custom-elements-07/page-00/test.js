import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.case","ce.data.defined-no-setter","ce.data.is-attribute","ce.data.setter","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.untracked","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-00; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"attr baz=[object Object]"
				],
				[
					{
						"foo": "true"
					},
					{
						"Bar": "o:2",
						"fooBar": "o:2"
					}
				],
				[
					{
						"baz": "[object Object]",
						"is": "x-f1907page00-b",
						"onbar": "[object Object]"
					},
					{}
				],
				[
					{
						"baz": "true",
						"foo": "p[object Object]",
						"foobar": "true"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"foo": "true"
					},
					{
						"Bar": "o:2",
						"fooBar": "o:2"
					}
				],
				[
					{
						"baz": "[object Object]",
						"is": "x-f1907page00-b",
						"onbar": "[object Object]"
					},
					{}
				],
				[
					{
						"baz": "true",
						"foo": "p[object Object]",
						"foobar": "true"
					},
					{}
				]
			],
			[
				[
					"attr baz=() => 1"
				],
				[
					{
						"bar": "() => 1",
						"foo": "[object Object]"
					},
					{
						"Bar": "o:2",
						"fooBar": "f:1"
					}
				],
				[
					{
						"baz": "() => 1",
						"is": "x-f1907page00-b",
						"onbar": "() => 1"
					},
					{}
				],
				[
					{
						"baz": "true",
						"foo": "p() => 1",
						"foobar": "true"
					},
					{
						"baz": "o:2"
					}
				]
			],
			[
				[
					"attr baz=b"
				],
				[
					{
						"bar": "b"
					},
					{
						"Bar": "o:2",
						"fooBar": "s:b"
					}
				],
				[
					{
						"baz": "b",
						"is": "x-f1907page00-b",
						"onbar": "b"
					},
					{}
				],
				[
					{
						"foo": "pb",
						"foobar": "true"
					},
					{
						"baz": "o:2"
					}
				]
			],
			[
				[
					"attr baz=() => 1"
				],
				[
					{
						"bar": "() => 1",
						"foo": "() => 1"
					},
					{
						"Bar": "o:2",
						"fooBar": "f:1"
					}
				],
				[
					{
						"baz": "() => 1",
						"is": "x-f1907page00-b",
						"onbar": "() => 1"
					},
					{}
				],
				[
					{
						"baz": "() => 1",
						"foo": "p() => 1",
						"foobar": "true"
					},
					{
						"baz": "o:2"
					}
				]
			],
			[
				[
					"attr baz=null"
				],
				[
					{
						"foo": "1,2"
					},
					{
						"Bar": "o:2",
						"fooBar": "u"
					}
				],
				[
					{
						"is": "x-f1907page00-b"
					},
					{}
				],
				[
					{
						"baz": "() => 1",
						"foo": "p",
						"foobar": "true"
					},
					{
						"baz": "a:1:1,2"
					}
				]
			],
			[
				[],
				[
					{
						"foo": "[object Object]"
					},
					{
						"Bar": "o:2",
						"fooBar": "u"
					}
				],
				[
					{
						"is": "x-f1907page00-b"
					},
					{}
				],
				[
					{
						"baz": "() => 1",
						"foo": "p",
						"foobar": "true"
					},
					{
						"baz": "o:2"
					}
				]
			],
			[
				[
					"attr baz=7"
				],
				[
					{
						"bar": "7",
						"foo": "0"
					},
					{
						"Bar": "o:2",
						"fooBar": "i:7"
					}
				],
				[
					{
						"baz": "7",
						"is": "x-f1907page00-b",
						"onbar": "7"
					},
					{}
				],
				[
					{
						"baz": "0",
						"foo": "p7",
						"foobar": "true"
					},
					{
						"baz": "o:2"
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
