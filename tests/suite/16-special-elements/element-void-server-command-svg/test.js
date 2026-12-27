import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.void', 'svelte-element.server'],
	description: 'Server rendering outputs a svelte:element with a void element name without content, also for command and inside svg',
	kind: 'ssr',
	testServer({ html, assert }) {
		assert.match(html, /<command>/);
		assert.match(html, /<link>/);
		assert.doesNotMatch(html, /content|<\/command|<\/link/);
	}
});
