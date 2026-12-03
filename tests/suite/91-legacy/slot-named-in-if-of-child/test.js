import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.named', 'legacy.slot.content-scope'],
	description: 'A named slot element inside an if block of the child renders its content when the block appears; other slot content keeps following the parent state (ported from runtime-legacy/bitmask-overflow-slot-6)',
	kind: 'runtime',
	html: '<div><button slot="target">inside 1</button></div><button class="out">outside</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('div').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><button slot="target">inside 1</button><div slot="content">Open</div></div><button class="out">outside</button>');
		target.querySelector('.out').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><button slot="target">inside 2</button><div slot="content">Open</div></div><button class="out">outside</button>');
	}
});
