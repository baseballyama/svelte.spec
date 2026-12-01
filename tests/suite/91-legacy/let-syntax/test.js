import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.syntax', 'legacy.let.default', 'legacy.let.rename'],
	description: 'let: directives may have white space around = and modifiers, which are ignored',
	kind: 'runtime',
	html: '123'
});
