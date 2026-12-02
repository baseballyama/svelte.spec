import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.runes-invalid'],
	description: 'In runes mode, export specifiers of let bindings are exports of the instance, not props',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	props: { x: 10, z: 20 },
	html: '<button>1</button>',
	test({ target, assert, flushSync, instance }) {
		assert.equal(instance.x, 1);
		assert.equal(instance.z, 2);
		target.querySelector('button').click();
		flushSync();
		assert.equal(instance.x, 2);
	}
});
