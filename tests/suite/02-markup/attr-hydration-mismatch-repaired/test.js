import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.update', 'attr.runtime.nullish-removed', 'attr.spread.removed', 'attr.runtime.hydration-src'],
	description: 'During hydration, attributes other than src, srcset and the href of link elements take the client value: changed values are set, attributes whose client value is nullish are removed and new ones are added (also with spread attributes)',
	kind: 'runtime',
	modes: ['hydrate'],
	test: ({ target, assert }) => {
		const div = /** @type {HTMLDivElement} */ (target.querySelector('div'));
		assert.equal(div.getAttribute('class'), 'bar');
		assert.equal(div.hasAttribute('id'), false);
		assert.equal(div.getAttribute('title'), 't');
		const [a, b] = target.querySelectorAll('a');
		assert.equal(a.getAttribute('href'), '/foo');
		assert.equal(b.getAttribute('href'), '/foo');
		assert.equal(target.querySelector('p')?.hasAttribute('data-test'), false);
	}
});
