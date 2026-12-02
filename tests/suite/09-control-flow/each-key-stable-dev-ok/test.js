import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.volatile'],
	description: 'In development mode, key expressions that give the same value when evaluated twice (an object element, a computed string, a number from the context and the index) do not throw each_key_volatile, initially and after a reorder',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>reverse</button><p><span>1</span><span>2</span></p><p><span>1</span><span>2</span></p><p><span>1</span><span>2</span></p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		for (const p of target.querySelectorAll('p')) {
			assert.htmlEqual(p.innerHTML, '<span>2</span><span>1</span>');
		}
	}
});
