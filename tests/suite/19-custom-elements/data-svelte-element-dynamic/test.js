import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.setter', 'ce.data.update', 'svelte-element.custom-element-props'],
	description: 'Ported from runtime-browser/dynamic-element-custom-element: a defined custom element, written directly or through svelte:element, receives null, undefined and Strings through its setter; when svelte:element switches to div the value becomes an attribute (client only)',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, target, flushSync }) {
		const section = target.querySelector('section');
		const click = (c) => {
			target.querySelector('.' + c).click();
			flushSync();
		};
		assert.htmlEqual(section.innerHTML, '<ce-t-dynamic-named id="a">Hello null!</ce-t-dynamic-named><ce-t-dynamic-named id="b">Hello null!</ce-t-dynamic-named>');
		click('undef');
		assert.htmlEqual(section.innerHTML, '<ce-t-dynamic-named id="a">Hello undefined!</ce-t-dynamic-named><ce-t-dynamic-named id="b">Hello undefined!</ce-t-dynamic-named>');
		click('foo');
		assert.htmlEqual(section.innerHTML, '<ce-t-dynamic-named id="a">Hello foo!</ce-t-dynamic-named><ce-t-dynamic-named id="b">Hello foo!</ce-t-dynamic-named>');
		click('null-tag');
		assert.htmlEqual(section.innerHTML, '<ce-t-dynamic-named id="b">Hello foo!</ce-t-dynamic-named>');
		click('div');
		assert.htmlEqual(section.innerHTML, '<div name="foo" id="a"></div><ce-t-dynamic-named id="b">Hello foo!</ce-t-dynamic-named>');
		click('ce');
		assert.htmlEqual(section.innerHTML, '<ce-t-dynamic-named id="a">Hello foo!</ce-t-dynamic-named><ce-t-dynamic-named id="b">Hello foo!</ce-t-dynamic-named>');
	}
});
