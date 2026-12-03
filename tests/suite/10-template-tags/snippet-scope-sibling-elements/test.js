import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.scope.not-outside'],
	description: 'Two snippets of the same name in sibling elements are distinct; each element renders its own (ported from runtime-runes/snippet-deconflict). Client only: the server output of the reference implementation is defective here (see the NOTE of the clause and snippet-scope-not-outside-server)',
	kind: 'runtime',
	modes: ['client'],
	html: '<button>push</button><div><p>a1</p><p>a2</p></div><div><p>b1</p><p>b2</p></div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>push</button><div><p>a1</p><p>a2</p><p>a3</p></div><div><p>b1</p><p>b2</p><p>b3</p></div>');
	}
});
