import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.const-order'],
	description: 'In runes mode const tags and declaration tags of one fragment are evaluated in source order: a const tag reads a preceding declaration tag and a declaration tag reads a preceding const tag',
	kind: 'runtime',
	html: '<button>inc</button><p>11 22 23</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>12 24 25</p>');
	}
});
