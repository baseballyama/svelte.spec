import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.initial', 'key.change', 'key.same', 'key.server'],
	description: 'With experimental.async enabled, key blocks recreate their content when the key changes and keep it otherwise, including a key expression that contains an await expression',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>next</button><p><span>1</span></p><p><b>1</b></p>',

	async test({ target, assert, tick }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		const [p1, p2] = target.querySelectorAll('p');
		const span = p1.querySelector('span');
		const b = p2.querySelector('b');
		assert.htmlEqual(p2.innerHTML, '<b>1</b>');

		button.click();
		await tick();
		assert.htmlEqual(p1.innerHTML, '<span>2</span>');
		assert.notEqual(p1.querySelector('span'), span);
		assert.htmlEqual(p2.innerHTML, '<b>2</b>');
		assert.notEqual(p2.querySelector('b'), b);
		const b2 = p2.querySelector('b');

		button.click();
		await tick();
		assert.htmlEqual(p2.innerHTML, '<b>3</b>');
		assert.equal(p2.querySelector('b'), b2);
	}
});
