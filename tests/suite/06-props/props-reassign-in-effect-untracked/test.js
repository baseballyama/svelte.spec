import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.local'],
	description: 'Assigning a prop inside an effect does not make the effect depend on the prop: later local assignments do not re-run it (ported from runtime-runes/props-assignment-tracking; no server mode: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>true</button>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>false</button>');
		button.click();
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>false</button>');
		assert.deepEqual(logs, ['effect']);
	}
});
