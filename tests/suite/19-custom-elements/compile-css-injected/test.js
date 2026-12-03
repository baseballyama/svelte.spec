import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'The styles of a custom element component mounted as an ordinary component are injected into the document head by the component, once, when its first instance is created, even with css: external. The test does not assume that no CSS is returned by the compiler (implementation-defined, Annex E of 17-styling): it counts the style elements of the head relative to a baseline taken before the child exists',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { customElement: true, css: 'external' },
	html: '<button>show</button><p>parent</p>',

	test({ assert, target, flushSync }) {
		const before = document.head.querySelectorAll('style').length;
		target.querySelector('button').click();
		flushSync();
		const [, child1, child2] = target.querySelectorAll('p');
		assert.htmlEqual(child1.outerHTML + child2.outerHTML, '<p class="red">child</p><p class="red">child</p>');
		assert.equal(document.head.querySelectorAll('style').length, before + 1);
		assert.equal(getComputedStyle(child1).color, 'rgb(255, 0, 0)');
		assert.notEqual(getComputedStyle(target.querySelectorAll('p')[0]).color, 'rgb(255, 0, 0)');
	}
});
