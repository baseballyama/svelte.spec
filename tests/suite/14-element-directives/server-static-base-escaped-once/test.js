import { defineTest } from '#harness';

export default defineTest({
	spec: ['class.server', 'style.server'],
	description: "Server rendering escapes the static class and style attributes of elements with class: and style: directives, and a static value of a style: directive, once (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],

	testServer({ html, assert }) {
		const body = html.replace(/<!--[^]*?-->/g, '');
		const spans = body.match(/<span[^>]*>/g);
		assert.match(spans[0], /class="a&amp;b on"/);
		assert.ok(spans[1].includes('--x: a&amp;b'));
		assert.ok(spans[2].includes('--y: a&amp;b'));
		assert.ok(!body.includes('&amp;amp;'));
	}
});
