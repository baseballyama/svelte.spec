import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.teardown-media', 'legacy.on.modifier.once', 'legacy.on.modifier.capture'],
	description: 'on: directives with modifiers (once, capture, preventDefault and stopPropagation) on a media element behave as their modifiers say while the element exists (once calls at most once; capture runs before a listener of a descendant), and their listeners are removed when the element is destroyed',
	kind: 'runtime',
	test({ target, assert, flushSync, logs, window }) {
		const video = target.querySelector('video');
		const source = target.querySelector('source');
		video.dispatchEvent(new window.Event('play'));
		video.dispatchEvent(new window.Event('play'));
		source.dispatchEvent(new window.Event('pause', { bubbles: true }));
		const before = new window.Event('volumechange', { cancelable: true });
		video.dispatchEvent(before);
		assert.equal(before.defaultPrevented, true);
		assert.deepEqual(logs, ['once', 'capture', 'source', 'prevent']);
		target.querySelector('button').click();
		flushSync();
		video.dispatchEvent(new window.Event('play'));
		video.dispatchEvent(new window.Event('pause'));
		const change = new window.Event('volumechange', { cancelable: true });
		video.dispatchEvent(change);
		assert.deepEqual(logs, ['once', 'capture', 'source', 'prevent']);
		assert.equal(change.defaultPrevented, false);
	}
});
