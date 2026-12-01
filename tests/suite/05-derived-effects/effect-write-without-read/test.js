import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.self-invalidation"],
	description: "An effect that writes a value it does not read, or reads only inside untrack, is not re-run by its own write",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>inc</button><output>1 1</output>',
	ssrHtml: '<button>inc</button><output>0 0</output>',
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '2 2');
		assert.deepEqual(logs, [['effect', 0], ['effect', 1]]);
	}
});
