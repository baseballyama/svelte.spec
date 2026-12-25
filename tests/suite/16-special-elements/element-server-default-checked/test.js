import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.default-value', 'svelte-element.attributes'],
	description: "Server rendering outputs the defaultValue and defaultChecked of a svelte:element that renders an input as value and checked attributes, given as attributes or by a spread attribute (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],

	testServer({ html, assert }) {
		const inputs = html.match(/<input[^>]*>/g);
		assert.equal(inputs.length, 4);
		for (const input of inputs.slice(0, 2)) assert.match(input, / checked=""/);
		for (const input of inputs.slice(2)) assert.match(input, / value="v"/);
	}
});
