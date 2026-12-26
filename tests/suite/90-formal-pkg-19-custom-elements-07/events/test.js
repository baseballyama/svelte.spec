import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.event-attribute","ce.data.is-attribute","ce.data.setter"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario events; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"ONfoo=o:1"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907events-b"
					},
					{}
				],
				[
					{},
					{}
				]
			],
			[
				[
					"call A"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907events-b"
					},
					{}
				],
				[
					{},
					{}
				]
			],
			[
				[
					"call B"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907events-b"
					},
					{}
				],
				[
					{},
					{}
				]
			],
			[
				[
					"ONfoo=o:2"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907events-b"
					},
					{}
				],
				[
					{},
					{}
				]
			],
			[
				[
					"call C"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907events-b"
					},
					{}
				],
				[
					{},
					{}
				]
			],
			[
				[
					"call D"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907events-b"
					},
					{}
				],
				[
					{},
					{}
				]
			],
			[
				[
					"call E"
				],
				[
					{},
					{}
				],
				[
					{
						"is": "x-f1907events-b"
					},
					{}
				],
				[
					{},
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
