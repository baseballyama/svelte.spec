import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.component.forward', 'event.spread.precedence'],
	description: 'When a component spreads its props onto an element, the handler that comes last among the attributes and spreads written on the component is called (adapted from runtime-runes/event-attribute-spread-collision)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		assert.deepEqual(logs, ['spread', 'attribute']);
	}
});
