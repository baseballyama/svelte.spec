import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.runes-invalid'],
	description: 'In runes mode an export specifier of a let binding is an export, not a prop, and is not an error',
	kind: 'compile',
	warnings: []
});
