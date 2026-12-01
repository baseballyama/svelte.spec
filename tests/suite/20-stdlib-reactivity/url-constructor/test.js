import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.url.constructor","lib.reactivity.builtins.subclass"],
	description: "new SvelteURL accepts the arguments of new URL, is an instance of URL and throws a TypeError for an invalid URL",
	kind: "runtime",

	test({ module: m, assert }) {
		const url = new m.SvelteURL('/a?x=1#h', 'https://example.com/base/');
		assert.ok(url instanceof URL);
		assert.equal(url.href, 'https://example.com/a?x=1#h');
		assert.equal(new m.SvelteURL(url).href, url.href);
		assert.equal(new m.SvelteURL(new URL('https://a.test/')).hostname, 'a.test');
		assert.equal(URL.prototype.toString.call(url), url.href);
		assert.throws(() => new m.SvelteURL('not a url'), TypeError);
		assert.throws(() => new m.SvelteURL('/relative'), TypeError);
	}
});
