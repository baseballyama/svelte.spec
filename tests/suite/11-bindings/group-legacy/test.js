import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.radio', 'bind.group.checkbox', 'bind.server.group'],
	description: 'bind:group works in legacy mode with ordinary component variables (from the Svelte test server-side-rendering/bindings-group)',
	kind: 'runtime',
	compileOptions: { runes: false },
	ssrHtml: '<div>Cheese</div><input type="radio" value="Plain" checked /><input type="radio" value="Whole wheat" /><input type="checkbox" value="Beans" /><input type="checkbox" value="Cheese" checked /><p>Plain</p>',

	test({ target, assert, flushSync }) {
		const [plain, wheat, beans, cheese] = target.querySelectorAll('input');
		assert.deepEqual([plain.checked, wheat.checked, beans.checked, cheese.checked], [true, false, false, true]);
		wheat.click();
		beans.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'Whole wheat');
		assert.htmlEqual(target.querySelector('div').innerHTML, 'Beans,Cheese');
	}
});
