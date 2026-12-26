import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.scope.closure', 'decl.state'],
	description: 'A snippet block that is a child of an element reads the state of a declaration tag of the fragment around the element, not a copy of it (expected failure: the reference evaluates the declaration a second time in the element)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div><i>0</i></div><button>0</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><i>1</i></div><button>1</button>');
	}
});
