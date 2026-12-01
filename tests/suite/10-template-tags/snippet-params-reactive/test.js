import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.reactive", "render.args-reactive", "snippet.hydrate"],
	description: "When an argument changes, the snippet content is updated in place without recreating its DOM nodes",
	kind: "runtime",
	html: "<button>inc</button><p>10</p><span>a</span>",

	test({ target, assert, flushSync }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>20</p><span>b</span>');
		assert.equal(target.querySelector('p'), p);
	}
});
