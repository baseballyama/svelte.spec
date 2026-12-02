import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.bind', 'store.sub.mutate'],
	description: 'Binding a component prop to a member of a store subscription, at any depth, writes through set, without runtime warnings in development mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<input><input><p>a b</p>',
	ssrHtml: '<input value="a"><input value="b"><p>a b</p>',

	test({ target, assert, flushSync, window, logs }) {
		const [i1, i2] = target.querySelectorAll('input');
		i1.value = 'x';
		i1.dispatchEvent(new window.Event('input'));
		flushSync();
		i2.value = 'y';
		i2.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<input><input><p>x y</p>');
		assert.deepEqual(logs, [['a', 'a'], ['a', 'x']]);
	}
});
