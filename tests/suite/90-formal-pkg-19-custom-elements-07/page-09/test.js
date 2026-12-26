import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.case","ce.data.defined-no-setter","ce.data.event-attribute","ce.data.is-attribute","ce.data.setter","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-09; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"attr foo=true",
					"attr foobar=",
					"ONbar=b:false",
					"attr foo="
				],
				[
					{
						"bar": "false",
						"foo": "true",
						"onbar": "false"
					},
					{}
				],
				[
					{
						"foobar": "",
						"is": "x-f1907page09-b"
					},
					{}
				],
				[
					{
						"data-x": "pfalse",
						"foo": ""
					},
					{}
				]
			],
			[
				[
					"attr foobar=1,2",
					"ONbar=o:1",
					"attr foo=1,2"
				],
				[
					{
						"bar": "[object Object]",
						"foo": "true",
						"onbar": "[object Object]"
					},
					{}
				],
				[
					{
						"foobar": "1,2",
						"is": "x-f1907page09-b"
					},
					{}
				],
				[
					{
						"data-x": "p[object Object]",
						"foo": "1,2"
					},
					{}
				]
			],
			[
				[
					"attr foobar=[object Object]",
					"ONbar=n",
					"attr foo=[object Object]"
				],
				[
					{
						"foo": "true"
					},
					{}
				],
				[
					{
						"foobar": "[object Object]",
						"is": "x-f1907page09-b"
					},
					{}
				],
				[
					{
						"data-x": "p",
						"foo": "[object Object]"
					},
					{}
				]
			],
			[
				[
					"attr foobar=null",
					"attr foo=null"
				],
				[
					{
						"foo": "true"
					},
					{}
				],
				[
					{
						"is": "x-f1907page09-b"
					},
					{}
				],
				[
					{
						"data-x": "p"
					},
					{}
				]
			],
			[
				[
					"ONbar=s:b"
				],
				[
					{
						"bar": "b",
						"foo": "true",
						"onbar": "b"
					},
					{}
				],
				[
					{
						"is": "x-f1907page09-b"
					},
					{}
				],
				[
					{
						"data-x": "pb"
					},
					{}
				]
			],
			[
				[
					"attr foobar=1,2",
					"ONbar=u",
					"attr foo=1,2"
				],
				[
					{
						"foo": "true"
					},
					{}
				],
				[
					{
						"foobar": "1,2",
						"is": "x-f1907page09-b"
					},
					{}
				],
				[
					{
						"data-x": "p",
						"foo": "1,2"
					},
					{}
				]
			],
			[
				[
					"attr foobar=() => 2",
					"ONbar=b:false",
					"attr foo=() => 2"
				],
				[
					{
						"bar": "false",
						"foo": "true",
						"onbar": "false"
					},
					{}
				],
				[
					{
						"foobar": "() => 2",
						"is": "x-f1907page09-b"
					},
					{}
				],
				[
					{
						"data-x": "pfalse",
						"foo": "() => 2"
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
						"bar": "false",
						"foo": "true",
						"onbar": "false"
					},
					{}
				],
				[
					{
						"foobar": "() => 2",
						"is": "x-f1907page09-b"
					},
					{}
				],
				[
					{
						"data-x": "pfalse",
						"foo": "() => 2"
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
