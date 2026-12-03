import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.slide.warning"],
	description: "In development mode, transition:slide on an inline element emits transition_slide_display when the transition runs (the outro), not on the initial render, which plays no intro",
	compileOptions: { dev: true },
	level: "diagnostic",
	runtimeWarnings: ["transition_slide_display"],
	html: "<button>toggle</button><span>inline</span>",
	kind: "runtime",
	test({ target, assert, flushSync, raf, warnings }) {
		raf.tick(20);
		assert.deepEqual([...warnings], [], 'no warning before the transition runs');
		target.querySelector('button').click();
		flushSync();
		raf.tick(40);
		assert.deepEqual([...warnings], ['transition_slide_display']);
	},
});
