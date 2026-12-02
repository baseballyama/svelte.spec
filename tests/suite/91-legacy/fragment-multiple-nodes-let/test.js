import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.slot', 'legacy.let.named-slot', 'legacy.slot.multiple'],
	description: 'A svelte:fragment passes several nodes without a wrapper to a slot rendered in an each block, each instance receiving its own slot props',
	kind: 'runtime',
	html: '<dt>0</dt><dd>a</dd><dt>1</dt><dd>b</dd><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<dt>0</dt><dd>a</dd><dt>1</dt><dd>b</dd><dt>2</dt><dd>c</dd><button>x</button>');
	}
});
