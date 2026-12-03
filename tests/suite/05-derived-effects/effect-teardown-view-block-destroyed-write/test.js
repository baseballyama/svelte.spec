import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write"],
	description: "A write by an onDestroy callback of a component destroyed during a flush takes effect and is rendered, while a sibling teardown that ran earlier saw the value from before the flush. Effects only run on the client (ported from runtime-runes/effect-teardown-eager-block-write)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>1:55</p>');
		assert.deepEqual(logs, ['sibling teardown: value=0', 'child teardown: value=55']);
	}
});
