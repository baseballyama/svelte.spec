import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.mount-option', 'component.mount.context'],
	description: 'The context option of mount provides the context entries seen by the mounted component; setContext in the component does not modify the given Map (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><div></div><output></output>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><div><p>from mount true</p></div><output>false</output>');
	}
});
