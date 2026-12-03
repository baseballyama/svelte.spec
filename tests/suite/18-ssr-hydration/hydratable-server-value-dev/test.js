import { defineTest } from '#harness';

/** parses server output with the DOM, so that the serialization of the markup (quoting, attribute order) is not compared */
const parse = (html) => {
	const t = document.createElement('template');
	t.innerHTML = html;
	return t.content;
};

export default defineTest({
	spec: ['api.hydratable.server.value', 'api.hydratable.server.same-key', 'api.hydratable.server.script', 'api.hydratable.server.clobbering-equal'],
	description: 'In development mode, hydratable calls the first fn once per key and returns the first value for the same key; an equal second value, an object or an awaited primitive, does not fail the render (covers server-side-rendering/hydratable-clobbering-but-ok); the head starts with one script',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	html: '<p>true 1 second first first</p>',
	testServer({ head, assert, logs }) {
		assert.equal(logs.filter((l) => l === 'fn1').length, 1);
		const parsed = parse(head);
		assert.equal(parsed.firstElementChild?.tagName, 'SCRIPT');
		assert.equal(parsed.querySelectorAll('script').length, 1);
	}
});
