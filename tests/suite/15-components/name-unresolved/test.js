import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.name.unresolved'],
	description: 'Instantiating a component element whose name resolves to no binding and no global variable throws a ReferenceError (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>mount</button><output></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'ReferenceError');
	}
});
