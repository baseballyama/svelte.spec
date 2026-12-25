import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.accessor-fallback'],
	description:
		'Setting an accessor to undefined assigns the value of a fallback expression that reads a prop or a state variable; it is an assignment, so the prop does not follow the fallback expression while the props object has a value for it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { customElement: true },
	props: { b: 5, c: 5 },
	html: '<p>5 5</p>',

	test({ assert, target, instance, flushSync }) {
		instance.b = undefined;
		assert.equal(instance.b, 2);
		instance.c = undefined;
		assert.equal(instance.c, 10);
		assert.htmlEqual(target.innerHTML, '<p>2 10</p>');

		instance.inc();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>2 10</p>');
		instance.c = undefined;
		assert.htmlEqual(target.innerHTML, '<p>2 20</p>');
	}
});
