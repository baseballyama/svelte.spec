import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.server.no-css"],
	description: "Near miss: the same component compiled without customElement and with css: \"injected\" adds its style sheet to the head",
	kind: 'ssr',
	compileOptions: { css: 'injected' },
	html: '<p>styled</p>',
	testServer({ assert, html, head }) {
		// The text of the style sheet is implementation-defined; check that its rules apply.
		const styles = document.createElement('div');
		styles.innerHTML = head;
		assert.ok(styles.querySelector('style'));
		const container = document.createElement('div');
		container.innerHTML = html;
		document.head.append(...styles.childNodes);
		document.body.append(container);
		assert.equal(getComputedStyle(container.querySelector('p')).color, 'rgb(255, 0, 0)');
		container.remove();
	}
});
