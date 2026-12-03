import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.error.boundary', 'derived.error'],
	description: 'A derived whose owner is null (declared at the top level of a Svelte module) that throws makes the read throw, even when the reader is a component inside an error boundary; the boundary is not triggered. Event handlers only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>read</button><button>inc</button>',
	test({ assert, target, logs, flushSync }) {
		const [read, inc] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		read.click();
		flushSync();
		assert.deepEqual(logs, ['caught boom']);
		assert.htmlEqual(target.innerHTML, '<button>read</button><button>inc</button>');
		inc.click();
		flushSync();
		read.click();
		assert.deepEqual(logs, ['caught boom', ['value', 2]]);
	}
});
