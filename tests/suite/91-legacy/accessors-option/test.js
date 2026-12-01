import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.accessors.option'],
	description: 'With the accessors option, the object returned by mount has a getter and a setter for each prop; the setter updates the DOM synchronously',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { accessors: true },
	warnings: ['options_deprecated_accessors'],
	html: '<p>1</p>',
	test({ assert, instance, target }) {
		assert.equal(instance.value, 1);
		instance.value = 5;
		assert.htmlEqual(target.innerHTML, '<p>5</p>');
		assert.equal(instance.value, 5);
	}
});
