import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.named-slot', 'legacy.slot.attribute', 'legacy.slot.props-reactive'],
	description:
		'A let: directive on an element with slot="default" receives the slot props of the default slot',
	kind: 'runtime',
	html: '<div><p slot="default">1</p></div><button>+1</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><p slot="default">2</p></div><button>+1</button>');
	}
});
