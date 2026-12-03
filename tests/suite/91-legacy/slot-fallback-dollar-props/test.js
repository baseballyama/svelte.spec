import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.fallback', 'legacy.slot.forward', 'legacy.props.dollar-props'],
	description: 'Fallback content of a slot element that is itself the default slot content of another component reads $$props of its own component and is updated when a prop changes (ported from runtime-legacy/component-slot-fallback-6)',
	kind: 'runtime',
	html: '<button>x</button> {"value":""}',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>x</button> {"value":"x"}');
	}
});
