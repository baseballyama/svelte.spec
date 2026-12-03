import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.fromstore.reactive'],
	description: 'A $derived class field that reads fromStore(...).current, created outside any reaction and read by an effect root and by the template, follows every value of the store (in the server mode only the server-rendered HTML is compared; ported from runtime-runes/derived-unowned-10)',
	kind: 'runtime',
	html: '<button>+</button><p>dark</p>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		logs.length = 0;
		button.click();
		flushSync();
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['light', 'dark', 'light']);
		assert.htmlEqual(p.innerHTML, 'light');
	}
});
