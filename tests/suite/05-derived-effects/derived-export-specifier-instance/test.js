import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.export.instance-specifier', 'derived.export'],
	description: 'An export specifier of a derived in the instance script of a component is accepted and makes it a component export whose value is the current value of the derived',
	kind: 'runtime',
	html: '<button>inc</button>',
	test({ assert, target, instance, flushSync }) {
		assert.equal(instance.d, 0);
		target.querySelector('button').click();
		flushSync();
		assert.equal(instance.d, 2);
	}
});
