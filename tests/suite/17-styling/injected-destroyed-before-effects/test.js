import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.injected.client'],
	description: 'An instance adds its style sheet when its first effects run: one that is unmounted before that adds none (no server mode: mount() is called by the test)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, document, flushSync, instance }) {
		const { mount, unmount, Item } = instance.api;
		const styles = () => document.head.querySelectorAll('style').length;
		unmount(mount(Item, { target }));
		flushSync();
		assert.equal(styles(), 0);
		const item = mount(Item, { target });
		flushSync();
		assert.equal(styles(), 1);
		unmount(item);
	}
});
