import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.fallback', 'legacy.slot.props-reactive', 'legacy.slot.multiple'],
	description: 'Each instance renders either the slot content (with its slot props) or the fallback content; a change of a slot prop updates only the slot content and a change of the value used by the fallback updates only the fallback (ported from runtime-legacy/component-slot-fallback-2)',
	kind: 'runtime',
	html: '<div><span>p</span></div><div><span>f</span></div><button class="p">p</button><button class="f">f</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('.p').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><span>p!</span></div><div><span>f</span></div><button class="p">p</button><button class="f">f</button>');
		target.querySelector('.f').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><span>p!</span></div><div><span>f?</span></div><button class="p">p</button><button class="f">f</button>');
	}
});
