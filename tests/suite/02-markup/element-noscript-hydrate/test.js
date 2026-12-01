import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.element.noscript-hydrate'],
	description: 'Hydration keeps the server-rendered noscript element with its attributes and content, and hydrates the following nodes (client and server modes are covered by element-noscript)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<noscript class="a" data-x="1"><p>no js</p></noscript><p>Count: 1</p>',
	test: ({ target, assert, flushSync }) => {
		const noscript = target.querySelector('noscript');
		assert.equal(noscript.getAttribute('class'), 'a');
		assert.equal(noscript.getAttribute('data-x'), '1');
		assert.htmlEqual(noscript.innerHTML, '<p>no js</p>');
		flushSync();
		assert.htmlEqual(target.children[1].outerHTML, '<p>Count: 1</p>');
	}
});
