import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.delegated', 'event.handler.reevaluated'],
	description: 'A handler declared in the instance script that reads a variable shadowed by an each block context reads the instance variable (ported from runtime-runes/event-attribute-delegation-6)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>item</button>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['instance']);
	}
});
