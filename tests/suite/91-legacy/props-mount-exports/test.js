import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.exports'],
	description: 'Exported functions are properties of the object returned by mount; props are not, without the accessors option',
	kind: 'runtime',
	modes: ['client'],
	props: { value: 3 },
	html: '<p>3</p>',
	test({ assert, instance }) {
		assert.equal(instance.double(), 6);
		assert.equal('value' in instance, false);
	}
});
