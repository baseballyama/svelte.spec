import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.update-depth"],
	description: "In development mode, an effect that starts looping after a click makes the flush throw effect_update_depth_exceeded; a later flush does not throw again (ported from runtime-runes/effect-loop-infinite). Not in server mode: effects do not run on the server",
	kind: "runtime",
	modes: ["client", "hydrate"],
	compileOptions: {"dev":true},
	runtimeError: "effect_update_depth_exceeded",
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		let error;
		try {
			flushSync();
		} catch (e) {
			error = e;
		}
		assert.ok(error);
		flushSync();
		throw error;
	}
});
