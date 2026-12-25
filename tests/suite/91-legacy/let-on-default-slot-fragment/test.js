import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.named-slot', 'legacy.fragment.slot', 'legacy.slot.props-reactive'],
	description:
		'A let: directive on a svelte:fragment with slot="default" receives the slot props of the default slot',
	kind: 'runtime',
	html: '<div><i>1</i></div><button>+1</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><i>2</i></div><button>+1</button>');
	}
});
