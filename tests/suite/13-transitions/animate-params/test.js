import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.params'],
	description: 'The parameters of an animate directive are evaluated when the animation starts; changing them does not start an animation',
	kind: 'runtime',

	test({ target, assert, flushSync, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		window.Element.prototype.getBoundingClientRect = function () {
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};

		try {
			const [reverse, speed] = target.querySelectorAll('button');
			speed.click();
			flushSync();
			assert.deepEqual(logs, []);
			reverse.click();
			flushSync();
			assert.deepEqual([...logs].sort(), ['i1 {"speed":2}', 'i2 {"speed":2}']);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
