import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.exports', 'legacy.props.specifier-class'],
	description: 'An export specifier of a class declaration is an export, not a prop (proposed expected failure: the reference compiles it as a prop and throws when the class is read)',
	kind: 'runtime',
	html: '<p>function</p>',
	test({ assert, instance }) {
		assert.equal(typeof instance.Foo, 'function');
	}
});
