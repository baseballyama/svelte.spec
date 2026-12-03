import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.dispatch'],
	description: 'A listener of a component event may dispatch a new event of its own component with data from the first one (ported from runtime-legacy/component-events-data)',
	kind: 'runtime',
	test({ target, assert, logs }) {
		const [foo, bar] = target.querySelectorAll('button');
		bar.click();
		foo.click();
		bar.click();
		assert.deepEqual(logs, ['bar', 'foo', 'bar']);
	}
});
