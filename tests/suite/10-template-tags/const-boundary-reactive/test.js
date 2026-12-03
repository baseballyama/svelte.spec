import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.reactive', 'const.placement'],
	description: 'In runes mode a const tag that is a direct child of svelte:boundary is reactive (ported from runtime-runes/const-tag-boundary)',
	kind: 'runtime',
	html: '<button>increment</button><p>2</p>',

	test({ target, assert, flushSync }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.equal(p.innerHTML, '4');
	}
});
