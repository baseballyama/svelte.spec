import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.accessors.option', 'legacy.accessors.svelte-options'],
	description: 'The accessors of a hydrated instance read and write each prop, including a prop without a default, and the setter flushes',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	props: { other: 'o' },
	html: '<p>1 o</p>',
	test({ assert, instance, target, logs }) {
		assert.equal(instance.other, 'o');
		instance.value = 2;
		assert.deepEqual(logs, [['value', 1], ['value', 2]]);
		instance.other = 'p';
		assert.htmlEqual(target.innerHTML, '<p>2 p</p>');
		assert.equal(instance.value, 2);
	}
});
