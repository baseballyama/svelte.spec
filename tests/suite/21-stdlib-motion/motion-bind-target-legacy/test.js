import { defineTest } from '#harness';

const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
}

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
	spec: ["lib.motion.spring.target-setter","lib.motion.tween.target-setter"],
	description: "Unmarked legacy mode (no runes option and no syntax that marks the component, sec-unmarked-legacy): bind:value to spring.target and tween.target: input sets the target through the setter, and the current value follows in frames",
	html: '<input type="number"><input type="number"><p>0 0</p>',
	ssrHtml: '<input type="number" value="0"><input type="number" value="0"><p>0 0</p>',
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const [a, b] = target.querySelectorAll('input');
		const p = target.querySelector('p');
		assert.equal(a.value, '0');
		a.value = '10';
		a.dispatchEvent(new window.Event('input', { bubbles: true }));
		b.value = '10';
		b.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.equal(p.textContent, '0 0');
		raf.tick(raf.time + 50);
		const [s, t] = p.textContent.split(' ').map(Number);
		assert.ok(s > 0 && s < 10, 'spring moving: ' + s);
		close(assert, t, 5, 'tween at 50');
		runFrames(raf, raf.time, () => {}, () => p.textContent !== '10 10');
	},
});
