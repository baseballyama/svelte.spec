import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.write"],
	description: "A teardown sees a derived read by the template with its value from before the flush, and after writing its dependency sees it re-evaluated. Effects only run on the client (ported from runtime-runes/effect-teardown-connected-derived-dependency-written)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	html: "<button>go</button><p>0</p>",
	test({ assert, target, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [{ a: 0, b: 0 }, { a: 5, b: 25 }]);
	}
});
