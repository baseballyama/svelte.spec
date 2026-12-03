import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.per-instance', 'bind.group.radio'],
	description: 'Radio buttons in two instances of a component are in different binding groups, but stay consistent through the shared bound value',
	kind: 'runtime',
	ssrHtml: '<input type="radio" value="a" checked /><input type="radio" value="b" /><output>a</output>',

	test({ target, assert, flushSync, mode }) {
		// when a hydrated control loses its server-rendered value/checked/text default is implementation-defined (Annex E)
		if (mode === 'client') assert.htmlEqual(target.innerHTML, '<input type="radio" value="a" /><input type="radio" value="b" /><output>a</output>');
		const [a, b] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.checked, true);

		b.click();
		flushSync();
		assert.equal(output.textContent, 'b');
		assert.equal(a.checked, false);
		assert.equal(b.checked, true);
	}
});
