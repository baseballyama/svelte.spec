import { defineTest } from '#harness';

export default defineTest({
	spec: ['style.important', 'style.spread', 'style.server'],
	description: 'The important modifier of a style: directive is kept on an element with a spread attribute',
	kind: 'runtime',
	test({ target, assert }) {
		const { style } = target.querySelector('p');
		assert.deepEqual([style.color, style.getPropertyPriority('color')], ['red', 'important']);
		assert.deepEqual([style.width, style.getPropertyPriority('width')], ['1px', '']);
	},
	testServer({ html, assert }) {
		const doc = new globalThis.window.DOMParser().parseFromString('<!doctype html><body>' + html, 'text/html');
		const { style } = doc.querySelector('p');
		assert.deepEqual([style.color, style.getPropertyPriority('color')], ['red', 'important']);
		assert.deepEqual([style.width, style.getPropertyPriority('width')], ['1px', '']);
	}
});
