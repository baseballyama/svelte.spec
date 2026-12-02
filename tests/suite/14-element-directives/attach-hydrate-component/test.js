import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.hydrate', 'attach.component.spread'],
	description: 'During hydration an attachment passed to a component is applied to the server-rendered element the component spreads its props onto (hydrate mode only: the check compares with the element present before hydration)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>child</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [['same node', true, 'child']]);
	}
});
