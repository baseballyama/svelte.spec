import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.element', 'bind.this.timing', 'bind.server.omitted'],
	description: 'bind:this assigns the element after the component has been mounted and before its $effect callbacks run; it is undefined during initialization and in pre-effects of the first run',
	kind: 'runtime',
	ssrHtml: '<canvas></canvas>',

	test({ assert, logs, target }) {
		assert.deepEqual(logs, ['init undefined', 'pre undefined', 'effect CANVAS', 'pre CANVAS']);
	}
});
