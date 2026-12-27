import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props', 'legacy.slot.props-reactive'],
	description: 'A property of a spread attribute of a slot element wins over an attribute of the same name, before or after it, and over an earlier spread attribute; without it the attribute is the slot prop',
	kind: 'runtime',
	html: '<p>first a|second b|attribute c</p><button>clear</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>attribute a|attribute b|attribute c</p><button>clear</button>');
	}
});
