import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.insert', 'html-tag.update', 'html-tag.server'],
	description: 'HTML tags inside svelte:head (also inside a block and in a child component) insert their markup into the head, and switching the branch replaces it (ported from runtime-legacy/raw-mustache-inside-head, head-if-else-raw-dynamic, hydration/head-html-and-component and server-side-rendering/head-html-and-component)',
	kind: 'runtime',
	html: '<button>switch</button>',
	head: '<meta name="bar" content="bar"><meta name="main" content="main"><meta name="nested_html" content="nested_html"><meta name="nested" content="nested">',

	test({ target, assert, flushSync, document }) {
		const metas = () => [...document.head.querySelectorAll('meta')].map((m) => m.name).join(',');
		assert.equal(metas(), 'bar,main,nested_html,nested');
		target.querySelector('button').click();
		flushSync();
		assert.equal(metas(), 'foo,main,nested_html,nested');
		target.querySelector('button').click();
		flushSync();
		assert.equal(metas(), 'bar,main,nested_html,nested');
	}
});
