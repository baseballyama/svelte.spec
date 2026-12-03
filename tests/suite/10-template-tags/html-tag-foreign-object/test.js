import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.namespace', 'html-tag.update'],
	description: 'Inside foreignObject the markup of an HTML tag is parsed in the HTML namespace, also after an update (ported from runtime-legacy/svg-html-tag3)',
	kind: 'runtime',
	html: '<button>change</button><svg><foreignObject><circle cx="25" r="24"></circle></foreignObject></svg>',

	test({ target, assert, flushSync }) {
		const ns = () => target.querySelector('circle').namespaceURI;
		assert.equal(target.querySelector('svg').namespaceURI, 'http://www.w3.org/2000/svg');
		assert.equal(ns(), 'http://www.w3.org/1999/xhtml');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><svg><foreignObject><circle cx="50" r="24"></circle></foreignObject></svg>');
		assert.equal(ns(), 'http://www.w3.org/1999/xhtml');
	}
});
