import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ['css.scope.own-elements', 'css.analysis.class-dynamic'],
	description: 'A class attribute made of an expression and text keeps its classes and bears the scope in server output (ported from the reference test server-side-rendering/head-raw-elements-content)',
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },
	html: '<div class="bar baz">bar</div><div class="foo bar baz">bar</div>',

	test({ target, assert, window }) {
		for (const div of target.querySelectorAll('div')) assert.equal(window.getComputedStyle(div).color, 'rgb(255, 0, 0)');
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			const divs = root.querySelectorAll('div');
			assert.equal(divs.length, 2);
			for (const div of divs) assert.equal(cs(div).color, 'rgb(255, 0, 0)');
		});
	}
});
