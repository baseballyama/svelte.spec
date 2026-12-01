import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'The styles of a custom element component are injected into the document head once when it is mounted as an ordinary component, even with css: external',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { customElement: true, css: 'external' },
	html: '<p>parent</p><p class="red">child</p><p class="red">child</p>',

	test({ assert, target }) {
		const [parent, child] = target.querySelectorAll('p');
		assert.equal(getComputedStyle(child).color, 'rgb(255, 0, 0)');
		assert.notEqual(getComputedStyle(parent).color, 'rgb(255, 0, 0)');
		assert.equal(document.head.querySelectorAll('style').length, 1);
	}
});
