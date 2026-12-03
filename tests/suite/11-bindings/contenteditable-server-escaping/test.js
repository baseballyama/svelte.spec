import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.content'],
	description: 'Server rendering escapes the value of bind:innerText and bind:textContent and inserts the value of bind:innerHTML unescaped (from the Svelte test contenteditable-bindings-escaped); the output is parsed, so the choice of escapes and the serialization of the valueless attribute are not asserted',
	kind: 'ssr',

	testServer({ html, assert }) {
		const template = document.createElement('template');
		template.innerHTML = html;
		const divs = template.content.querySelectorAll('div');
		assert.equal(divs.length, 3, html);
		const script = "<script>alert('x')</script>";
		for (const div of [divs[0], divs[1]]) {
			assert.equal(div.getAttribute('contenteditable'), '', html);
			assert.equal(div.children.length, 0, html);
			assert.equal(div.textContent, script, html);
		}
		assert.equal(divs[2].getAttribute('contenteditable'), '', html);
		assert.equal(divs[2].children.length, 1, html);
		assert.equal(divs[2].children[0].localName, 'script', html);
		assert.equal(divs[2].children[0].textContent, "alert('x')", html);
	}
});
