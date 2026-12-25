import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.server', 'html.select.server-compare'],
	description: "Server rendering compares the value of a select with static option values and text that contain an ampersand by their decoded text (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],

	testServer({ html, assert }) {
		const body = html.replace(/<!--[^]*?-->/g, '');
		assert.equal(body.match(/<option[^>]* selected/g)?.length, 3);
		assert.ok(!body.includes('&amp;amp;'));
	}
});
