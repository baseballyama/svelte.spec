import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.content-scope', 'legacy.slot.default'],
	description: 'An if block at the start of default slot content is inserted before the following content when the parent state changes, and removed again (ported from runtime-legacy/component-slot-if-block-before-node)',
	kind: 'runtime',
	html: '<button>toggle</button><div><p>unconditional</p></div>',
	test({ target, assert, flushSync }) {
		const b = target.querySelector('button');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><p>conditional</p><p>unconditional</p></div>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><div><p>unconditional</p></div>');
	}
});
