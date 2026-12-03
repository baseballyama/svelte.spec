import { defineTest } from '#harness';

export default defineTest({
spec: ['source.interface.module-exports-not-instance', 'source.interface.instance-export-functions'],
	description: 'Module script exports are not properties of the instance exports object (server rendering exposes no instance)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>42</p>',

	test({ instance, assert }) {
		assert.ok(!Object.hasOwn(instance, 'answer'));
		assert.equal(instance.hello(), 'hi');
	}
});
