import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.content'],
	description: 'Server rendering escapes the value of bind:innerText and bind:textContent and inserts the value of bind:innerHTML unescaped (from the Svelte test contenteditable-bindings-escaped)',
	kind: 'ssr',

	testServer({ html, assert }) {
		assert.ok(html.includes('<div contenteditable="">&lt;script>alert(\'x\')&lt;/script></div>'), html);
		assert.equal(html.split('&lt;script>').length, 3, html);
		assert.ok(html.includes('<div contenteditable=""><script>alert(\'x\')</script></div>'), html);
	}
});
