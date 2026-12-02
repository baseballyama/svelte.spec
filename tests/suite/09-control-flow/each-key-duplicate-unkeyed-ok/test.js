import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.duplicate', 'each.keyed-determination'],
	description: 'Equal elements are not duplicate keys in an unkeyed block, in a block keyed by its index, or when the key expression makes them distinct, in development mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>add</button><p><span>a</span><span>a</span></p><p><span>a</span><span>a</span></p><p><span>a</span><span>a</span></p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		for (const p of target.querySelectorAll('p')) {
			assert.htmlEqual(p.innerHTML, '<span>a</span><span>a</span><span>a</span>');
		}
	}
});
