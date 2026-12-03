import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.namespace'],
	description: 'An HTML tag inside an svg element that is created after an update parses its markup in the SVG namespace (ported from runtime-legacy/raw-svg and hydration/raw-svg)',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><svg><circle cx="200" cy="500" r="200"></circle></svg>');
		assert.equal(target.querySelector('circle').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
