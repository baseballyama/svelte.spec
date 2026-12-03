import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server', 'svelte-element.create'],
	description: 'A svelte:element whose tag is title, style or script renders its text content, including the value of an expression tag without < or & (ported from server-side-rendering/head-svelte-components-raw-content)',
	kind: 'runtime',
	html: '<title>lorem</title><style>.ipsum { display: block; }</style><script>console.log(true);</script>',
	test({ target, assert }) {
		const [title, style, script] = target.children;
		assert.equal(title.textContent, 'lorem');
		assert.equal(style.textContent, '.ipsum { display: block; }');
		assert.equal(script.textContent, 'console.log(true);');
	}
});
