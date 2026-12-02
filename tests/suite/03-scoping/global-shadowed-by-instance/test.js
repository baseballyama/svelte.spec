import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution', 'scope.global'],
	description: 'An instance declaration named like a global shadows the global in the template; the global stays reachable as a property',
	kind: 'runtime',
	html: '<button>potato</button><p>5</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>potato</button><p>3</p>');
	}
});
