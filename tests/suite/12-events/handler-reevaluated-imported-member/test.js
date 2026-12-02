import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated', 'event.handler.imports'],
	description: 'A handler expression that is a member of an imported object is read at each dispatch (ported from runtime-runes/event-attribute-import). Client only: the module state is shared between modes.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	test({ target, assert, logs }) {
		const [click, change, back] = target.querySelectorAll('button');
		click.click();
		change.click();
		click.click();
		back.click();
		click.click();
		assert.deepEqual(logs, ['a', 'b', 'a']);
	}
});
