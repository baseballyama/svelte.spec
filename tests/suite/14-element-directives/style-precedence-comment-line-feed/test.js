import { defineTest } from '#harness';

export default defineTest({
	spec: ['style.precedence', 'style.server'],
	description: 'A comment with a line feed in the style attribute does not hide the declaration that follows it: a style: directive replaces that declaration',
	kind: 'runtime',
	test({ target, assert }) {
		const { style } = target.querySelector('div');
		assert.deepEqual([style.color, style.width], ['', '1px']);
	},
	testServer({ html, assert }) {
		const doc = new globalThis.window.DOMParser().parseFromString('<!doctype html><body>' + html, 'text/html');
		const { style } = doc.querySelector('div');
		assert.deepEqual([style.color, style.width], ['', '1px']);
	}
});
