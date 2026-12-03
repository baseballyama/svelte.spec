import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.falsy'],
	description: 'A falsy tag value renders neither the element nor its content, and its actions and attachments are not applied',
	kind: 'runtime',
	html: '<p>end</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
