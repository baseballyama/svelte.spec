import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.readonly-initial', 'bind.media.time-ranges', 'bind.server.omitted'],
	description: 'Read-only media bindings are written at setup; time ranges are arrays of { start, end } objects',
	kind: 'runtime',
	ssrHtml: '<audio></audio><output>["?","?","?","?","?","?"]</output>',

	test({ target, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '[[],[],[],false,false,0]');
	}
});
