import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.event-uppercase', 'attr.runtime.event-not-attribute'],
	description: 'ONCLICK is not an event attribute: the client assigns the onclick property, the server serializes the function as an attribute',
	kind: 'runtime',
	test: ({ target, assert, logs, mode }) => {
		const button = target.querySelector('button');
		// in hydrate mode the content attribute comes from the server output
		if (mode === 'client') assert.equal(button.hasAttribute('onclick'), false);
		assert.equal(typeof button.onclick, 'function');
		button.click();
		assert.deepEqual(logs, ['clicked']);
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes('onclick="'));
	}
});
