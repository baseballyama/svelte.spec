import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/async-transition-pending-boundary
export default defineTest({
	spec: ['transition.outro.wait'],
	description: 'With experimental.async, removing a branch with a transition whose content never resolved lets the boundary show its resolved content; once the duration of the transition has elapsed, the branch is gone',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>hide</button><p>pending</p>',

	async test({ target, assert, tick, raf, logs }) {
		await tick();
		const [hide] = target.querySelectorAll('button');
		hide.click();
		await tick();
		raf.tick(110);
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><p>sibling</p>');
		assert.deepEqual(logs, ['effect ran']);
	}
});
