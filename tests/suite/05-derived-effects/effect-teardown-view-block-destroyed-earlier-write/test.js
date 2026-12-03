import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.destroy"],
	description: "The teardown of an effect of a block destroyed by a user effect sees the event handler's write that caused the destruction and the condition written by the user effect still at its value from before the flush, also when another user effect wrote earlier in the round. Effects only run on the client (ported from runtime-runes/effect-teardown-eager-block-earlier-write)",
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
