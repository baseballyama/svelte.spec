import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.set'],
	description: '$set applies a value that differs from the one that the props object holds, also after an accessor changed the prop; equal values change nothing (client only: the test creates the instance)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { compatibility: { componentApi: 4 } },
	test({ module, assert }) {
		const { Child, flushSync } = module;
		const target = document.createElement('div');
		const text = () => target.querySelector('p').textContent;
		const c = new Child({ target, props: { a: 1 } });
		c.$set({ b: 1 });
		flushSync();
		assert.equal(text(), '1 1');

		// the accessor of a prop of options.props writes the props object
		c.a = 2;
		c.$set({ a: 1 });
		flushSync();
		assert.equal(text(), '1 1');

		// options.props did not have b: the instance has a value of its own, and the props object still holds 1
		c.b = 2;
		c.$set({ b: 1 });
		flushSync();
		assert.equal(text(), '1 2');
		c.$set({ b: 3 });
		flushSync();
		assert.equal(text(), '1 3');
		c.$destroy();
	}
});
