import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.placement.ssr-dev'],
	description: 'Dev-mode server rendering does not report elements that are valid against their parent and every other ancestor (a p and a dt inside div inside dl inside section inside form)',
	kind: 'ssr',
	level: 'diagnostic',
	compileOptions: { dev: true },
	testServer: ({ head, assert }) => {
		assert.doesNotMatch(head, /node_invalid_placement_ssr/);
	}
});
