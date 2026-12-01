import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.component'],
	description: 'Any binding name, including element binding names and modifiers, is accepted on a component',
	kind: 'compile',
	warnings: []
});
