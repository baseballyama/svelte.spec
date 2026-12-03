import { defineTest } from '#harness';

const tags = ['x-é', 'x-a.b_c·d', 'x-', 'x-1-2', 'DIV', 'My-Element', 'h1', 'x-😀'];

export default defineTest({
	spec: ['svelte-element.server.invalid-tag', 'svelte-element.server'],
	description: 'Server rendering accepts tag names at the edges of the valid-name pattern: non-ASCII, ".", "_" and "·" after the hyphen, a trailing hyphen, digits, uppercase letters and astral code points',
	kind: 'ssr',
	testServer({ html, assert }) {
		// comments (hydration markers) are implementation-defined
		html = html.replace(/<!--[\s\S]*?-->/g, '');
		for (const tag of tags) {
			assert.ok(html.includes('<' + tag + '>' + tag + '</' + tag + '>'), tag + ': ' + html);
		}
	}
});
