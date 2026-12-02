import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.ns.dynamic-xmlns'],
	description: 'When the tag changes, the element is created in the namespace given by the current value of an expression xmlns attribute; null gives the HTML namespace (client only: the HTML parser ignores xmlns)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, assert }) {
		assert.equal(target.querySelector('path').namespaceURI, 'http://www.w3.org/2000/svg');
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('div').namespaceURI, 'http://www.w3.org/1999/xhtml');
	}
});
