import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.default', 'legacy.slot.props-reactive'],
	description: 'A let: binding can be used in the slot content of a nested component and updates with the slot prop (ported from runtime-legacy/component-slot-let-in-slot)',
	kind: 'runtime',
	html: '<b>a</b><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<b>b</b><button>x</button>');
	}
});
