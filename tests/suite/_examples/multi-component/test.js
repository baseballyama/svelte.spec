import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.components'],
	description: 'A parent passes props and callbacks to child components; a plain .js helper is imported',
	kind: 'runtime',
	html: '<ul><li>0:a <button>x</button></li><li>1:b <button>x</button></li></ul>',

	test({ target, assert, flushSync }) {
		const [first] = target.querySelectorAll('button');
		first.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<ul><li>0:b <button>x</button></li></ul>');
	}
});
