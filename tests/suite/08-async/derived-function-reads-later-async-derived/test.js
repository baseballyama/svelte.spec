import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend', 'async.derived.value'],
	description: 'Content that reads a derived whose expression calls a function that reads an async derived declared later waits for that async derived',
	kind: 'runtime',
	// in the reference, mounting throws and leaves the batch of the mount unprocessed
	isolate: true,
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>42</p>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>42</p>');
	}
});
