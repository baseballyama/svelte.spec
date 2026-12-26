import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.defined-no-setter","ce.data.event-attribute","ce.data.is-attribute","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-05; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"attr foo=1,2",
					"attr foobar=false",
					"attr foo=false"
				],
				[
					{
						"bar": "p1,2",
						"foo": "1,2",
						"foobar": "false"
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "false",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"foobar": "pfalse"
					},
					{
						"Bar": "a:1:1,2"
					}
				]
			],
			[
				[
					"attr foo=[object Object]",
					"attr foobar=true",
					"attr foo=true"
				],
				[
					{
						"bar": "p[object Object]",
						"foo": "[object Object]",
						"foobar": "true"
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "true",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"foobar": "ptrue"
					},
					{
						"Bar": "o:1"
					}
				]
			],
			[
				[
					"attr foo=",
					"attr foobar=",
					"attr foo="
				],
				[
					{
						"bar": "p",
						"foo": "",
						"foobar": ""
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"bar": "",
						"foobar": "p"
					},
					{
						"Bar": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"bar": "p",
						"foo": "",
						"foobar": ""
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"bar": "",
						"foobar": "p"
					},
					{
						"Bar": "o:1"
					}
				]
			],
			[
				[
					"attr foo=() => 2",
					"attr foobar=0",
					"attr foo=0"
				],
				[
					{
						"bar": "p() => 2",
						"foo": "() => 2",
						"foobar": "0"
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "0",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"bar": "() => 2",
						"foobar": "p0"
					},
					{
						"Bar": "o:1"
					}
				]
			],
			[
				[
					"attr foo=true",
					"attr foobar=[object Object]",
					"attr foo=[object Object]"
				],
				[
					{
						"bar": "ptrue",
						"foo": "true",
						"foobar": "[object Object]"
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "[object Object]",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"bar": "true",
						"foobar": "p[object Object]"
					},
					{
						"Bar": "o:1"
					}
				]
			],
			[
				[
					"attr foo=0",
					"attr foobar=",
					"attr foo="
				],
				[
					{
						"bar": "p0",
						"foo": "0",
						"foobar": ""
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"bar": "0",
						"foobar": "p"
					},
					{
						"Bar": "o:1"
					}
				]
			],
			[
				[
					"call h1"
				],
				[
					{
						"bar": "p0",
						"foo": "0",
						"foobar": ""
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"bar": "0",
						"foobar": "p"
					},
					{
						"Bar": "o:1"
					}
				]
			],
			[
				[
					"call h2"
				],
				[
					{
						"bar": "p0",
						"foo": "0",
						"foobar": ""
					},
					{}
				],
				[
					{
						"bar": "x",
						"foo": "",
						"is": "x-f1907page05-b"
					},
					{}
				],
				[
					{
						"bar": "0",
						"foobar": "p"
					},
					{
						"Bar": "o:1"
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
