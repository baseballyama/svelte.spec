import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.get-accessor", "state.proxy.set-accessor"],
	description: "Getters and setters of the initial object run with the proxy as this, so the state they use is tracked",
	kind: 'runtime',
	html: '<button>value</button><button>upper</button><p>SVELTE svelte</p>',

	test({ target, assert, flushSync }) {
		const [value, upper] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		value.click();
		flushSync();
		assert.equal(p.textContent, 'KIT kit');

		upper.click();
		flushSync();
		assert.equal(p.textContent, 'RUNES runes');
	}
});
