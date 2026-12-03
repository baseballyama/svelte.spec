import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-snippet-shadows-module', 'scope.top-level-snippet'],
	description: 'At the top level of the instance script, the name of a top-level snippet that is also declared by the module script resolves to the snippet (reference defect: the template constant-folds {kind} from the module declaration, although the instance script evaluates typeof s to "function"; not a hoisting defect)',
	kind: 'runtime',
	html: '<p>snippet 1</p><i>function</i>'
});
