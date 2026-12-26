import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.svelte-element.replace', 'transition.svelte-element.reselect'],
	description: 'When the tag of svelte:element changes from one name to another while an element with the new name is still being removed, that element is selected again and its outro is reversed; no element is created, and the element with the old name is destroyed at once without an outro',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs }) {
		const [none, i, b] = target.querySelectorAll('button');
		const section = /** @type {HTMLElement} */ (target.querySelector('section'));
		const names = () => [...section.children].map((e) => e.localName).sort();
		const first = section.children[0];
		raf.tick(200);
		logs.length = 0;

		none.click();
		flushSync();
		raf.tick(220);
		i.click();
		flushSync();
		raf.tick(240);
		assert.deepEqual(names(), ['b', 'i']);
		assert.deepEqual(logs, ['outrostart b', 'introstart i']);
		logs.length = 0;

		b.click();
		flushSync();
		assert.deepEqual(names(), ['b']);
		assert.equal(section.children[0], first);
		raf.tick(260);
		assert.deepEqual(logs, ['introstart b']);
		raf.tick(1000);
		assert.deepEqual(names(), ['b']);
		assert.equal(section.children[0], first);
		assert.deepEqual(logs, ['introstart b']);
	}
});
