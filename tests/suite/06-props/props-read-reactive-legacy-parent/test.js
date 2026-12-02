import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.reactive', 'props.fallback.undefined', 'props.fallback.reapply'],
	description: 'Props passed by a legacy-mode parent are read reactively by a runes-mode child, including in a $derived, and an undefined value uses the fallback',
	kind: 'runtime',
	html: '<button>inc</button><p>none 1 2</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>set 2 4</p>');
	}
});
