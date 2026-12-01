import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.spread', 'bind.runtime.spread'],
	description: 'The server renders the bound value over a property of the same name of a spread attribute, whatever the order, and after hydration the bound values are unchanged',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	ssrHtml: '<input value="bound" /><input value="bound" /><input type="checkbox" checked /><button>change</button><output>bound bound true</output>',

	test({ target, assert }) {
		const [a, b, box] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.value, 'bound');
		assert.equal(b.value, 'bound');
		assert.equal(box.checked, true);
		assert.equal(output.textContent, 'bound bound true');
	}
});
