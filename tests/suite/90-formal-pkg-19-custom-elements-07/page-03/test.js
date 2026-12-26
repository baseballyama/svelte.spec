import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.case","ce.data.defined-no-setter","ce.data.is-attribute","ce.data.setter","ce.data.untracked","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario page-03; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"fooBar=s:x",
					"fooBar=b:false",
					"baz=b:true"
				],
				[
					{},
					{}
				],
				[
					{
						"data-x": "",
						"is": "x-f1907page03-b"
					},
					{}
				]
			],
			[
				[
					"baz=s:a"
				],
				[
					{},
					{}
				],
				[
					{
						"data-x": "[object Object]",
						"is": "x-f1907page03-b"
					},
					{}
				]
			],
			[
				[
					"baz=o:1"
				],
				[
					{},
					{}
				],
				[
					{
						"data-x": "b",
						"is": "x-f1907page03-b"
					},
					{}
				]
			],
			[
				[
					"baz=s:"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907page03-b"
					},
					{}
				]
			],
			[
				[
					"baz=i:7"
				],
				[
					{},
					{}
				],
				[
					{
						"data-x": "() => 2",
						"is": "x-f1907page03-b"
					},
					{}
				]
			],
			[
				[
					"baz=n"
				],
				[
					{},
					{}
				],
				[
					{
						"data-x": "false",
						"is": "x-f1907page03-b"
					},
					{}
				]
			],
			[
				[
					"baz=f:2"
				],
				[
					{},
					{}
				],
				[
					{
						"data-x": "() => 2",
						"is": "x-f1907page03-b"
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
