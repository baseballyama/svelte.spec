import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.decl.initial-value', 'state.proxy.proxyable'],
	description: 'A $state variable initialized with a constant that a pattern binds to an object is deeply reactive, also when the destructured value is a primitive literal',
	kind: 'runtime',
	html: '<button>ab</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>xb</button>');
	}
});
