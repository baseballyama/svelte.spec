import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-notify", "state.proxy.has", "state.proxy.ownkeys"],
	description: "Adding a property re-runs reactions that enumerate keys or test the property with in; deleting it does too",
	kind: 'runtime',
	html: '<button>add</button><button>delete</button><p>a false {"a":1}</p>',

	test({ target, assert, flushSync }) {
		const [add, del] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		add.click();
		flushSync();
		assert.equal(p.textContent, 'a,b true {"a":1,"b":2}');

		del.click();
		flushSync();
		assert.equal(p.textContent, 'a false {"a":1}');
	}
});
