import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.url.component', 'lib.reactivity.url.composite', 'lib.reactivity.url.url-to-params', 'lib.reactivity.url.params-to-url'],
	description: 'The template of a component follows a SvelteURL changed through its setters and through its searchParams (ported from runtime-runes/reactive-url)',
	kind: 'runtime',
	html: '<output><p>https://svelte.dev/repl/hello-world?version=5.0</p><p>svelte.dev</p><p>/repl/hello-world</p><p>?version=5.0</p><p>5.0</p><p></p></output><button>hostname</button><button>pathname</button><button>search</button><button>href</button><button>append</button>',

	test({ target, assert, flushSync }) {
		const [hostname, pathname, search, href, append] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		hostname.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>https://kit.svelte.dev/repl/hello-world?version=5.0</p><p>kit.svelte.dev</p><p>/repl/hello-world</p><p>?version=5.0</p><p>5.0</p><p></p>');
		pathname.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>https://kit.svelte.dev/docs/introduction?version=5.0</p><p>kit.svelte.dev</p><p>/docs/introduction</p><p>?version=5.0</p><p>5.0</p><p></p>');
		search.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>https://kit.svelte.dev/docs/introduction?t=123</p><p>kit.svelte.dev</p><p>/docs/introduction</p><p>?t=123</p><p></p><p>123</p>');
		href.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>https://google.com/search?version=3</p><p>google.com</p><p>/search</p><p>?version=3</p><p>3</p><p></p>');
		append.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<p>https://google.com/search?version=3&amp;t=4</p><p>google.com</p><p>/search</p><p>?version=3&amp;t=4</p><p>3</p><p>4</p>');
	}
});
