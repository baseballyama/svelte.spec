import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.dollar-props', 'legacy.slot.props-reactive'],
	description: '$$props passed as a slot prop reflects the current props and excludes the slot content (ported from runtime-legacy/props-reactive-slot)',
	kind: 'runtime',
	html: '<h1>hi someprop</h1><button>Change</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<h1>changed someprop</h1><button>Change</button>');
	}
});
