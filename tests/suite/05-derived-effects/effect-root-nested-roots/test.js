import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root","effect.root.destroy","effect.root.independent","effect.root.server"],
	description: "An effect root created inside another is destroyed only when its own destroy function is called (here by the teardown of the outer root); effects of a destroyed root no longer run; on the server neither root function runs (ported from runtime-runes/effect-root)",
	kind: "runtime",
	test({ assert, target, logs, flushSync }) {
		const [b1, b2, b3] = target.querySelectorAll('button');
		b1.click();
		b2.click();
		flushSync();
		assert.deepEqual(logs, [0, 1]);
		b3.click();
		flushSync();
		assert.deepEqual(logs, [0, 1, 'cleanup 1', 'cleanup 2']);
		b1.click();
		b2.click();
		flushSync();
		assert.deepEqual(logs, [0, 1, 'cleanup 1', 'cleanup 2']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
