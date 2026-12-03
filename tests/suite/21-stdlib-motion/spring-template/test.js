import { defineTest } from '#harness';

/** Advances the clock frame by frame (every 16 ms from `from`) while `more()` is true; returns the last time. */
function runFrames(raf, from, each, more, limit = 2000) {
	let t = from;
	for (let i = 0; more(); i++) {
		if (i > limit) throw new Error('did not settle');
		t += 16;
		raf.tick(t);
		each(t, i);
	}
	return t;
}

export default defineTest({
	spec: ["lib.motion.spring.reactive"],
	description: "Runes mode: a template expression reading spring.current is updated after each frame in which the value changes",
	html: "<button>go</button><p>0</p>",
	compileOptions: { runes: true },
	kind: "runtime",
	test({ target, assert, raf, flushSync, instance }) {
		const [button] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		button.click();
		flushSync();
		assert.equal(p.textContent, '0');
		raf.tick(16);
		assert.notEqual(instance.spring.current, 0);
		assert.equal(p.textContent, String(instance.spring.current));
		runFrames(raf, 16, () => assert.equal(p.textContent, String(instance.spring.current)), () => instance.spring.current !== 10);
		assert.equal(p.textContent, '10');
	},
});
