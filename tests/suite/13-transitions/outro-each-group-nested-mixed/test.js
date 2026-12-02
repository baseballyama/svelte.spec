import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-each-mixed-completion
export default defineTest({
	spec: ['transition.outro.each-group', 'transition.outro.immediate', 'transition.config.defaults'],
	description: 'Removing all items of an animated each block: groups whose outros all finish immediately (duration 0, undefined, or no transition) are removed during the update; groups with a timed outro stay together until it finishes',
	kind: 'runtime',

	async test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();

		const containers = target.querySelectorAll('div');
		assert.equal(containers.length, 16);
		for (let i = 0; i < containers.length; i++) {
			// only groups containing a timed outro remain
			assert.equal(containers[i].children.length, i % 4 === 3 || i >= 12 ? 2 : 0, `group ${i}`);
		}

		raf.tick(400);
		assert.htmlEqual(target.innerHTML, '<button>remove</button>' + '<div></div>'.repeat(16));
	}
});
