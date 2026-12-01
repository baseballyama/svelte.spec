import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.boolean', 'attr.server.boolean'],
	description: 'An expression that evaluates to the empty String makes a boolean attribute absent, unlike the text-only empty value (expected to fail in server mode on the reference, which outputs the attribute)',
	kind: 'runtime',
	html: '<input><input><input required="">'
});
