import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.get', 'bind.component.function', 'bindable.not-bindable'],
	description:
		'A read of a bound prop calls the getter each time, except for a prop that the child assigns and does not declare with $bindable, whose getter is called again only after a signal that it read has changed (client and hydrate: reads after the component has been created)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ instance, assert }) {
		const calls = ([a, b, c, d]) => {
			assert.equal(b, a, 'the getter of x is not called again');
			assert.notEqual(d, c, 'the getter of y is called for each read');
			return a;
		};
		const before = calls(instance.reads());
		assert.equal(calls(instance.reads()), before);
		instance.change();
		const after = calls(instance.reads());
		assert.match(after, /^2,/);
		assert.equal(calls(instance.reads()), after);
	}
});
