import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.update","ce.data.setter","ce.data.defined-no-setter"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario update; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"der=i:1",
					"foo=s:a",
					"attr bar=1",
					"txt=s:a1-a",
					"attr baz=1"
				],
				[
					{
						"bar": "1",
						"baz": "1"
					},
					{}
				]
			],
			[
				[
					"attr bar=3",
					"txt=s:a3-a"
				],
				[
					{
						"bar": "3",
						"baz": "1"
					},
					{}
				]
			],
			[
				[
					"der=i:0",
					"attr bar=4",
					"txt=s:a4-a",
					"attr baz=0"
				],
				[
					{
						"bar": "4",
						"baz": "0"
					},
					{}
				]
			],
			[
				[
					"foo=s:b",
					"txt=s:a4-b"
				],
				[
					{
						"bar": "4",
						"baz": "0"
					},
					{}
				]
			],
			[
				[],
				[
					{
						"bar": "4",
						"baz": "0"
					},
					{}
				]
			],
			[
				[
					"der=i:1",
					"foo=n",
					"attr bar=5",
					"txt=s:a5-",
					"attr baz=1"
				],
				[
					{
						"bar": "5",
						"baz": "1"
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
