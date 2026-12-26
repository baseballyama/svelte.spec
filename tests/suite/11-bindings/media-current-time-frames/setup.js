// jsdom does not play media: `paused` is a property that the test sets.
if (typeof HTMLMediaElement !== 'undefined') {
	Object.defineProperty(HTMLMediaElement.prototype, 'paused', {
		configurable: true,
		get() {
			return !this.playing;
		}
	});
}
