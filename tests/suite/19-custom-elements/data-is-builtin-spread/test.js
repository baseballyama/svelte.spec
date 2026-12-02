import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.is-attribute'],
	description: 'Ported from runtime-runes/element-is-attribute: an element with an is attribute, with or without a spread attribute, is created as the customized built-in element (client only)',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, target, logs, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		const ctor = customElements.get('ce-t-x-button');
		assert.ok(b1 instanceof ctor);
		assert.ok(b2 instanceof ctor);
		b1.click();
		flushSync();
		assert.deepEqual(logs, ['works']);
		b2.click();
		flushSync();
		assert.deepEqual(logs, ['works', 'works']);
	}
});
