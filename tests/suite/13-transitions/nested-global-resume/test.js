import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.nested-global-resume', 'transition.outro.resume'],
	description: 'When removed content is selected again during its outros, global transitions in nested blocks reverse too',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [toggle] = target.querySelectorAll('button');
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		const span = /** @type {HTMLElement} */ (target.querySelector('span'));
		const i = /** @type {HTMLElement} */ (target.querySelector('i'));
		// on the client, mount plays the global intro
		raf.tick(100);
		toggle.click();
		flushSync();
		raf.tick(150);
		assert.equal(p.style.opacity, '0.5');
		assert.equal(span.style.opacity, '0.5');
		assert.equal(i.style.opacity, '');

		toggle.click();
		flushSync();
		raf.tick(175);
		assert.equal(p.style.opacity, '0.75');
		assert.equal(span.style.opacity, '0.75');
		raf.tick(200);
		assert.equal(target.querySelector('span'), span);
		assert.equal(span.style.opacity, '');
	}
});
