import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.undefined-object","ce.data.undefined-primitive","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario undefined; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[],
				[
					{
						"lit": "true",
						"num": "1"
					},
					{
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foobar": "a",
						"lit": "true",
						"num": "1"
					},
					{
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foobar": "a",
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "o:1",
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foobar": "a",
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "o:2",
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foobar": "() => 1",
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "o:2",
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "o:2",
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foobar": "5",
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "o:2",
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "o:2",
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foobar": "false",
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "o:2",
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foobar": "false",
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "a:1:1,2",
						"obj": "o:1"
					}
				]
			],
			[
				[],
				[
					{
						"foobar": "",
						"lit": "true",
						"num": "1"
					},
					{
						"fooBar": "a:1:1,2",
						"obj": "o:1"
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
