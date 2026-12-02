import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.read", "state.decl.write"],
	description: "A state variable read inside if, each, key, snippet, a component prop and svelte:element updates everywhere, including in a branch that is removed and re-created",
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [inc, toggle] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const all = (n, b = true) => (b ? `<b>${n}</b>` : '') + `<u>${n}</u><s>${n}</s><i>${n}</i><span>${n}</span><em data-c="${n}">${n}</em>`;

		assert.htmlEqual(output.innerHTML, all(0));
		inc.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, all(1));
		toggle.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, all(1, false));
		inc.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, all(2, false));
		toggle.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, all(2));
	}
});
