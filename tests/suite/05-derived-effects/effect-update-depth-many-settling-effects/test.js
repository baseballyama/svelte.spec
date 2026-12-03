import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.update-depth","effect.self-invalidation"],
	description: "A flush in which many effects (one per item of a large each block) each write state once and then settle does not throw effect_update_depth_exceeded (ported from runtime-runes/effect-loop-3)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.equal(target.querySelectorAll('span').length, 1234);
	}
});
