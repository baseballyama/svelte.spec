import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.self-reference'],
	description: 'In development mode, a derived read by the template that starts reading itself after a write makes the flush throw derived_references_self, and the DOM keeps its previous content (svelte sample derived-fn-recursive). Not in server mode: the self-reference only happens after a click',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<button>increment</button> 0',
	runtimeError: 'derived_references_self',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		let error;
		try {
			flushSync();
		} catch (e) {
			error = e;
		}
		assert.ok(error);
		assert.htmlEqual(target.innerHTML, '<button>increment</button> 0');
		throw error;
	}
});
