import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.import-mutation'],
	description: 'Mutating an import of the instance script in the component invalidates the expressions that read it',
	kind: 'runtime',
	modes: ['client'],
	html: '<button>0</button>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
	}
});
