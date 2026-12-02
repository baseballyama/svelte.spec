import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.render', 'legacy.on.forward-component', 'legacy.let.default'],
	description: 'svelte:self accepts on: directives (including forwarding) and slot content with let: directives like a component element',
	kind: 'runtime',
	html: '<button>leaf</button><i>2</i><i>1</i>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['seen at', 0], ['seen at', 1]]);
	}
});
