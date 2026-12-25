import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.template.coarse'],
	description:
		'In a marked legacy component, a call that reads an import is updated when a nested property of a state proxy changes that is the value of the import or of a property of it',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: false },
	html: '<button>1,1</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2,2</button>');
	}
});
