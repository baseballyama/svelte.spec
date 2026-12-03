import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.before-actions', 'event.attach.delegated'],
	description:
		'A delegated event (click) dispatched by a use: action or an attachment during its setup reaches the delegated handler of the element and of an ancestor, so the handler is recorded and the delegation root listens before actions and attachments run. The logs are compared as a set: the relative order of the actions of different elements belongs to 14-element-directives. Client and hydrate only: actions do not run on the server.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual([...logs].sort(), ['attach click', 'div click', 'use: click']);
	}
});
