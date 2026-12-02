import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.default'],
	description: 'A slot element inside svelte:element renders the slot content, also after the element is re-created (ported from runtime-legacy/slot-in-dynamic-element)',
	kind: 'runtime',
	html: '<div><b>content</b></div><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<section><b>content</b></section><button>x</button>');
	}
});
