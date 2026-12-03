import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.destroy"],
	description: "A child component created and destroyed in the same flush has its $effect.pre teardown see the values written earlier in that flush, including a derived of them, while the teardown of the writing effect sees the values from before the flush. Effects only run on the client (ported from runtime-runes/effect-teardown-eager-block-derived-cache)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button>');
		assert.deepEqual(logs, ['writer teardown: double=0', 'child setup: x=1 double=2', 'child teardown: x=1 double=2']);
	}
});
