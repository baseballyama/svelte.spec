import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.setter","ce.data.case","ce.data.update"],
	description: "The attributes of custom elements follow the model of SetCustomElementData (generated from the Lean model, scenario setters; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the log, and for each element its attributes and own properties
		const expected = [
			[
				[
					"fooBar=u",
					"foobar2=s:x",
					"inh=u",
					"own=u"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=s:a",
					"inh=s:a",
					"own=s:a"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=o:1",
					"inh=o:1",
					"own=o:1"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=o:2",
					"inh=o:2",
					"own=o:2"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=f:1",
					"inh=f:1",
					"own=f:1"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=n",
					"inh=n",
					"own=n"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=i:5",
					"inh=i:5",
					"own=i:5"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=u",
					"inh=u",
					"own=u"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=b:false",
					"inh=b:false",
					"own=b:false"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=a:1:1,2",
					"inh=a:1:1,2",
					"own=a:1:1,2"
				],
				[
					{},
					{}
				]
			],
			[
				[
					"fooBar=s:",
					"inh=s:",
					"own=s:"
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
