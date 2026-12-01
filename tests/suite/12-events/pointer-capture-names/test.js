import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attr.pointer-capture"],
	description: "ongotpointercapture and onlostpointercapture are not capture-phase click-like names",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, window }) {
		const [span] = target.querySelectorAll('span');
		span.dispatchEvent(new window.Event('gotpointercapture', { bubbles: true }));
		span.dispatchEvent(new window.Event('gotpointer', { bubbles: true }));
		span.dispatchEvent(new window.Event('lostpointercapture', { bubbles: true }));
		span.dispatchEvent(new window.Event('lostpointer', { bubbles: true }));
		assert.deepEqual(logs, ['got span', ['got', 3], ['lost capture', 1]]);
	}
});
