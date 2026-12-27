import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.skipped', 'attr.server.spread'],
	description: 'A function value of a spread property is not applied, also for class, style and value and for names that have a property (title, lang, hidden)',
	kind: 'runtime',
	html: '<div></div><input>',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('div').attributes.length, 0);
		assert.equal(target.querySelector('input').value, '');
	}
});
