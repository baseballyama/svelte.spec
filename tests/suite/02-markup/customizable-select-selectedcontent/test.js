import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.customizable-select.selectedcontent"],
	description: "On a host without customizable select support (jsdom), selectedcontent is an ordinary element whose content is left unchanged",
	kind: "runtime",
	modes: ["client"],
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const el = target.querySelector('select selectedcontent');
		assert.ok(el);
		assert.equal(el.childNodes.length, 0);
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('select').value, 'b');
		assert.equal(target.querySelector('selectedcontent').childNodes.length, 0);
	}
});
