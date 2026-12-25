import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.group'],
	description: "Server rendering compares a bound group with a static value attribute that contains an ampersand by its decoded text (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],

	testServer({ html, assert }) {
		const inputs = html.match(/<input[^>]*>/g);
		assert.equal(inputs.length, 2);
		for (const input of inputs) assert.match(input, / checked/);
	}
});
