import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

// the value (with ' !important' if important) of each of the given properties of every div
const props = (root, names) =>
	[...root.querySelectorAll('div')].map((el) =>
		names.map((name) => el.style.getPropertyValue(name) + (el.style.getPropertyPriority(name) ? ' !important' : ''))
	);

const NAMES = ['color', 'font-size', 'margin-top', 'border-top-width', 'width', 'height', 'background-image'];
const URL = 'url("https://placehold.co/100x100?text=;&font=roboto")';
const GRADIENT = 'linear-gradient(0deg, white 0%, red 100%)';

// per div: color, font-size, margin-top, border-top-width, width, height, background-image
const expected = (color, size, margin) => {
	const d = [color, size, margin];
	return [
		[...d, '', '', '', ''],
		[...d, '1px', '', '', ''],
		[...d, '1px', '', '', ''],
		[...d, '1px', '', '', ''],
		[...d, '', '', '', GRADIENT],
		[...d, '1px', '', '', ''],
		[...d, '', '', '', URL],
		[...d, '', '', '', URL],
		[...d, '', '', '', URL]
	];
};

export default defineTest({
	spec: ['style.precedence', 'style.update', 'style.absent', 'style.server', 'style.hydrate'],
	description: 'Every declaration of the style attribute with the CSS name of a directive is discarded, also when the property occurs several times and when the directive value is absent; declarations inside a CSS comment are ignored; a semicolon inside url(...), unquoted or quoted, does not end the declaration; the result is kept as directive values change',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const [margin, color, size, nosize] = target.querySelectorAll('button');
		assert.deepEqual(props(target, NAMES), expected('red', '18px !important', ''));
		margin.click();
		flushSync();
		assert.deepEqual(props(target, NAMES), expected('red', '18px !important', '1px'));
		color.click();
		flushSync();
		assert.deepEqual(props(target, NAMES), expected('yellow', '18px !important', '1px'));
		size.click();
		flushSync();
		assert.deepEqual(props(target, NAMES), expected('yellow', '10px !important', '1px'));
		nosize.click();
		flushSync();
		assert.deepEqual(props(target, NAMES), expected('yellow', '', '1px'));
	},
	testServer({ html, assert }) {
		assert.deepEqual(props(parse(html), NAMES), expected('red', '18px !important', ''));
	}
});
