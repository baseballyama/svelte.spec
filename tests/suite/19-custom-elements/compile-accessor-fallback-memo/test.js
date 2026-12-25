import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.accessor-fallback', 'props.fallback.memo'],
	description:
		'Setting an accessor to undefined assigns the fallback value that the prop already has: the fallback expression is not evaluated again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { customElement: true },
	html: '<p>0</p>',

	test({ assert, instance }) {
		const first = instance.d;
		assert.ok(Array.isArray(first));
		instance.d = undefined;
		assert.ok(instance.d === first);
	}
});
