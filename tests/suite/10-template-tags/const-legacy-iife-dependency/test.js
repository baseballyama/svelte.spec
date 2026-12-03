import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.reactive'],
	description: 'In legacy mode a const tag that reads another const tag through an immediately invoked function is updated when the other one changes (ported from runtime-legacy/const-tag-depends-on-const-tag)',
	kind: 'runtime',
	html: '<input><p>hello</p><p>hello</p>',
	ssrHtml: '<input value="hello"><p>hello</p><p>hello</p>',

	test({ target, assert, flushSync }) {
		const input = target.querySelector('input');
		input.value = 'goodbye';
		input.dispatchEvent(new Event('input'));
		flushSync();
		assert.htmlEqual(target.innerHTML.replace(/ value="[^"]*"/, ''), '<input><p>goodbye</p><p>goodbye</p>');
	}
});
