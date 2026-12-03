import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.css.not-injected', 'renderer.restrict.dom-components'],
	description: 'Near miss: with css: "injected" and the feature enabled (customRenderer: true), the styles of a DOM component are still injected: in client mode the component adds one style element to the head at runtime (the compiler returns no CSS for the harness to add), and the element is styled; in hydrate mode the styles come from the head of the server render, so only the styling is checked',
	kind: 'runtime',
	compileOptions: { css: 'injected', experimental: { customRenderer: true } },
	modes: ['client', 'hydrate'],
	html: '<p class="a">x</p>',
	test({ assert, target, window, logs, mode }) {
		if (mode === 'client') assert.deepEqual(logs, [1]);
		assert.equal(window.getComputedStyle(target.querySelector('p')).color, 'rgb(255, 0, 0)');
	}
});
