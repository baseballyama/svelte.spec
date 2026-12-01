import { defineTest } from '#harness';

export default defineTest({
spec: ['options.fragments'],
	description: 'fragments: "tree" produces the same DOM and behavior',
	kind: 'runtime',
	compileOptions: { fragments: 'tree' },
	html: '<div class="a"><span>text</span><button>0</button></div><svg><circle r="1"></circle></svg>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div class="a"><span>text</span><button>1</button></div><svg><circle r="1"></circle></svg>');
		assert.equal(target.querySelector('circle').namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
