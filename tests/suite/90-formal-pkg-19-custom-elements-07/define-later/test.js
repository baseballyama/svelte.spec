import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.setter","ce.data.undefined-object","ce.data.undefined-primitive","ce.data.defined-no-setter"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario define-later; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[],
				[
					{
						"foo": "a"
					},
					{
						"bar": "o:1",
						"baz": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foo": "b"
					},
					{
						"bar": "o:2",
						"baz": "o:2"
					}
				]
			],
			[
				[],
				[
					{
						"foo": "b"
					},
					{
						"bar": "o:2",
						"baz": "o:2"
					}
				]
			],
			[
				[
					"foo=o:1"
				],
				[
					{
						"baz": "[object Object]",
						"foo": "b"
					},
					{
						"bar": "o:1",
						"baz": "o:2"
					}
				]
			],
			[
				[
					"foo=n"
				],
				[
					{
						"baz": "c",
						"foo": "b"
					},
					{
						"bar": "s:c",
						"baz": "o:2"
					}
				]
			],
			[
				[
					"foo=s:d"
				],
				[
					{
						"foo": "b"
					},
					{
						"bar": "n",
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
