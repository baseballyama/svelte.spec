import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.change', 'each.render'],
	description: "When one effect changes the collection of an each block and a later effect of the same flush changes the key of the key block around it, which the collection reads too, the content is created anew with one item per element (client and hydrate only: about an update)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,

	test({ target, flushSync, assert }) {
		const [button] = target.querySelectorAll('button');
		flushSync();
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><p>a</p><p>b</p><p>2</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><p>a</p><p>b</p><p>b</p><p>3</p>');
	}
});
