import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-outro-teardown-derived-cache
export default defineTest({
	spec: ['transition.outro.teardown-view'],
	description: 'Teardowns of two units removed by the same batch see the sources written by it with their old values; a derived is recomputed for the second teardown rather than reusing the value cached for the first',
	kind: 'runtime',
	html: '<button>hide</button><button>change</button><div><p>first</p></div><div><p>second</p></div>',

	async test({ target, assert, flushSync, raf, tick, logs }) {
		const [hide, change] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		raf.tick(110);
		await tick();
		assert.deepEqual(logs, [['first', true, 0, 0]]);
		change.click();
		flushSync();
		raf.tick(210);
		await tick();
		assert.deepEqual(logs, [['first', true, 0, 0], ['second', true, 1, 2]]);
	}
});
