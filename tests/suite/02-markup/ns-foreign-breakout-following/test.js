import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.foreign-breakout', 'ns.foreign-breakout.render'],
	description:
		'The nodes after an element that ends foreign content are rendered in order, also those that follow in an outer SVG element; their namespace and their place are implementation-defined, so only the names and the text are checked (hydration is covered by ns-foreign-breakout)',
	kind: 'runtime',
	modes: ['client', 'server'],
	test({ target, assert }) {
		assert.deepEqual([...target.querySelectorAll('*')].map((el) => el.localName), ['svg', 'g', 'b', 'i', 'desc', 'p']);
		assert.equal(target.textContent, 'xyzend');
	}
});
