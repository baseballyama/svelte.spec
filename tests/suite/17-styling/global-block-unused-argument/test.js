import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.scope.unused'],
	description: 'An unused complex selector in the arguments of :is() in the selector of a global block rule does not match an element that acquires its id later',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, window, assert }) {
		const [a, b] = target.querySelectorAll('p');
		const color = (el) => window.getComputedStyle(el.querySelector('span')).color;
		b.id = 'u';
		assert.equal(color(a), 'rgb(255, 0, 0)');
		assert.notEqual(color(b), 'rgb(255, 0, 0)');
	}
});
