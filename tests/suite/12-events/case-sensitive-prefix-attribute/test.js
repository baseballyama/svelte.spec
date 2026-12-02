import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attr.case-sensitive', 'event.attr.type'],
	description: 'An attribute whose name starts with On is an ordinary attribute (set on the element, in HTML lower-cased); onBar listens to the type Bar',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<div class="a" onfoo="bar"></div>',
	test({ target, assert, logs, window }) {
		const div = target.querySelector('div');
		div.dispatchEvent(new window.Event('Foo'));
		div.dispatchEvent(new window.Event('foo'));
		div.dispatchEvent(new window.Event('bar'));
		div.dispatchEvent(new window.Event('Bar'));
		assert.deepEqual(logs, ['Bar']);
	}
});
