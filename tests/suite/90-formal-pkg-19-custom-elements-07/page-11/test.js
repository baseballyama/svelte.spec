import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.case","ce.data.defined-no-setter","ce.data.event-attribute","ce.data.is-attribute","ce.data.setter","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-11; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"attr foo=p",
					"attr foo=() => 2"
				],
				[
					{
						"bar": "true",
						"data-x": "x",
						"foo": "() => 2"
					},
					{}
				],
				[
					{
						"foo": "p",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true",
						"foo": "() => 2"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "true",
						"data-x": "x",
						"foo": "() => 2"
					},
					{}
				],
				[
					{
						"foo": "p",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true",
						"foo": "() => 2"
					},
					{}
				]
			],
			[
				[
					"attr foo=p[object Object]",
					"attr foo=null"
				],
				[
					{
						"bar": "true",
						"data-x": "x"
					},
					{}
				],
				[
					{
						"foo": "p[object Object]",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true"
					},
					{}
				]
			],
			[
				[
					"attr foo=p",
					"attr foo=[object Object]"
				],
				[
					{
						"bar": "true",
						"data-x": "x",
						"foo": "[object Object]"
					},
					{}
				],
				[
					{
						"foo": "p",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true",
						"foo": "[object Object]"
					},
					{}
				]
			],
			[
				[
					"attr foo=p() => 2"
				],
				[
					{
						"bar": "true",
						"data-x": "x",
						"foo": "[object Object]"
					},
					{}
				],
				[
					{
						"foo": "p() => 2",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true",
						"foo": "[object Object]"
					},
					{}
				]
			],
			[
				[
					"attr foo=pb",
					"attr foo=0"
				],
				[
					{
						"bar": "true",
						"data-x": "x",
						"foo": "0"
					},
					{}
				],
				[
					{
						"foo": "pb",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true",
						"foo": "0"
					},
					{}
				]
			],
			[
				[
					"attr foo=p0",
					"attr foo=() => 2"
				],
				[
					{
						"bar": "true",
						"data-x": "x",
						"foo": "() => 2"
					},
					{}
				],
				[
					{
						"foo": "p0",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true",
						"foo": "() => 2"
					},
					{}
				]
			],
			[
				[
					"attr foo=true"
				],
				[
					{
						"bar": "true",
						"data-x": "x",
						"foo": "true"
					},
					{}
				],
				[
					{
						"foo": "p0",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true",
						"foo": "true"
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
						"bar": "true",
						"data-x": "x",
						"foo": "true"
					},
					{}
				],
				[
					{
						"foo": "p0",
						"is": "x-f1907page11-b",
						"onbar": "true"
					},
					{}
				],
				[
					{
						"data-x": "true",
						"foo": "true"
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
