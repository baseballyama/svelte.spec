import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.initial', 'bind.value.input-event'],
	description: 'A binding inside an if block, a snippet or a key block is set up again with the current bound value whenever its block content is created again',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [toggle, b, key] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const get = (cls) => target.querySelector('input.' + cls);

		get('snippet').value = 'typed';
		get('snippet').dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, 'typed');
		assert.equal(get('if').value, 'typed');
		assert.equal(get('key').value, 'typed');

		toggle.click();
		flushSync();
		assert.equal(get('if'), null);
		b.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.equal(get('if').value, 'b');
		assert.equal(get('snippet').value, 'b');

		const old = get('key');
		key.click();
		flushSync();
		assert.notEqual(get('key'), old);
		assert.equal(get('key').value, 'b');
		get('key').value = 'k';
		get('key').dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, 'k');
	}
});
