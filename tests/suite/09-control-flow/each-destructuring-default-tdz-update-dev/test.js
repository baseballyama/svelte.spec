import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.tdz'],
	description: 'Development mode: a default value in the context pattern that refers to a binding declared later in the same pattern throws a ReferenceError also when an update makes the evaluation of the default value necessary (client only: there are no updates on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<button>remove</button><p>2</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>remove</button><p>ReferenceError</p>');
	}
});
