import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.hydrate.adopt', 'api.hydrate.adopt', 'hydrate.html.update'],
	description: "An HTML tag that is the only child of an element and whose value contains an empty comment is hydrated over its own server output: the nodes before and after the comment are adopted without a warning, and a later value replaces all of them (hydrate only: tests adoption)",
	kind: 'runtime',
	modes: ['hydrate'],
	props: { s: '<b>a</b><!----><i>b</i>' },
	html: "<div><b>a</b><i>b</i></div>",
	runtimeWarnings: [],
	test({ target, instance, assert, flushSync }) {
		assert.ok(instance.server.length > 0);
		assert.deepEqual([...target.querySelectorAll('*')].map((e) => instance.server.indexOf(e)), instance.server.map((_, i) => i));
		instance.change();
		flushSync();
		assert.htmlEqual(target.innerHTML, "<div><u>new</u></div>");
	}
});
