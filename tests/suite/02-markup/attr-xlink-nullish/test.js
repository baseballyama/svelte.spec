import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.nullish-removed', 'attr.runtime.xlink'],
	description: 'An xlink attribute whose value is null or undefined is absent, initially and after an update (expected failure on the client: the reference sets the text "null")',
	kind: 'runtime',
	compileOptions: { runes: true },
	ssrHtml: '<button>go</button> <svg><use xlink:href="#a"></use><use></use></svg>',
	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('use');
		assert.equal(b.hasAttribute('xlink:href'), false);
		assert.equal(a.getAttribute('xlink:href'), '#a');
		target.querySelector('button').click();
		flushSync();
		assert.equal(a.hasAttribute('xlink:href'), false);
	}
});
