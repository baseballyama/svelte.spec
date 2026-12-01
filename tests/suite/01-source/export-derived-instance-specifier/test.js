import { defineTest } from '#harness';

export default defineTest({
spec: ['source.export.derived', 'source.interface.instance-export-value'],
	description: 'An export specifier of the instance script may name a derived; the property reads its current value (server rendering exposes no instance)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>2</button>',

	test({ instance, target, assert, flushSync }) {
		assert.equal(instance.doubled, 2);
		target.querySelector('button').click();
		flushSync();
		assert.equal(instance.doubled, 4);
	}
});
