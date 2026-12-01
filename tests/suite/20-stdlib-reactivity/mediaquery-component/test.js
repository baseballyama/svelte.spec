import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.mediaquery.reactive","lib.reactivity.mediaquery.server"],
	description: "A component renders the fallback on the server and the live value on the client (no hydrate mode: the two outputs differ by design)",
	kind: "runtime",
	modes: ["client","server"],
	html: "<p>narrow</p><button>toggle</button>",
	ssrHtml: "<p>wide</p><button>toggle</button>",

	test({ target, assert, flushSync }) {
		const [p] = target.querySelectorAll('p');
		target.querySelector('button').click();
		flushSync();
		assert.equal(p.textContent, 'wide');
		target.querySelector('button').click();
		flushSync();
		assert.equal(p.textContent, 'narrow');
	}
});
