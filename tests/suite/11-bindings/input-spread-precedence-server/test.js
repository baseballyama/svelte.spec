import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.spread', 'bind.runtime.spread'],
	description: 'The server renders the bound value over a property of the same name of a spread attribute, whatever the order, and after hydration the bound values are unchanged (server and hydrate only: the client part is tested by input-spread-precedence; proposed expected failure: the reference renders the later of the two in source order, so the first input gets value="spread", which hydration then assigns to the bound value)',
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
