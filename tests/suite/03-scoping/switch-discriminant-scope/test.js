import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution'],
	description: 'The discriminant of a switch statement is evaluated outside the scope of its cases',
	kind: 'runtime',
	html: '<button>1 none</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2 inner</button>');
	}
});
