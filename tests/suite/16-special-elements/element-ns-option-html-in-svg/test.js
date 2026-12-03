import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.option', 'sec-svelteelementnamespace'],
	description:
		'With the default html namespace option, a svelte:element at the top level of a component that is rendered inside an svg element, and one in the content passed to a component that renders it inside an svg element, are created in the HTML namespace: the namespace comes from the compile option, not from the runtime parent (step 2a; client only: when hydrating, the elements were created by the HTML parser)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		assert.equal(target.querySelector('#item').namespaceURI, 'http://www.w3.org/1999/xhtml');
		assert.equal(target.querySelector('#snippet').namespaceURI, 'http://www.w3.org/1999/xhtml');
	}
});
