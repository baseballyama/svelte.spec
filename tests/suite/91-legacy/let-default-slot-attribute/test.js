import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.default', 'legacy.slot.attribute', 'legacy.slot.props-reactive'],
	description:
		'A child with slot="default" is default slot content: it sees the let: bindings of the component element',
	kind: 'runtime',
	html: '<div><p slot="default">1</p></div><button>+1</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><p slot="default">2</p></div><button>+1</button>');
	}
});
