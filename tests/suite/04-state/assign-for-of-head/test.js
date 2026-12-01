import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.decl.for-head'],
	description: 'A state variable that is the target of the head of a for-of statement is assigned by it, reactively',
	kind: 'runtime',
	html: '<button>1</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>3</button>');
	}
});
