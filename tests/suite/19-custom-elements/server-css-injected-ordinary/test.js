import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.server.no-css"],
	description: "Near miss: the same component compiled without customElement and with css: \"injected\" adds its style sheet to the head",
	kind: 'ssr',
	compileOptions: { css: 'injected' },
	html: '<p>styled</p>',
	testServer({ assert, head }) {
		assert.match(head, /<style[^>]*>[^<]*color: ?red/);
	}
});
