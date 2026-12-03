import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.destroy"],
	description: "The teardown of an effect of a block destroyed because a user effect wrote the block condition sees the block condition with its value from before the flush and the source written by the event handler with its new value. Effects only run on the client (ported from runtime-runes/effect-teardown-eager-block-old-value)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	html: "<button>increment</button><p>child</p>",
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>increment</button>');
		assert.deepEqual(logs, ['setup', 'teardown: count=1 show=true']);
	}
});
