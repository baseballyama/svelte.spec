import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.each', 'scope.assign.template-runtime'],
	description: 'The {:else} branch resolves names outside the each scope, so an assignment there updates the outer binding that the context shadows',
	kind: 'runtime',
	html: '<button>outer</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>changed</button>');
	}
});
