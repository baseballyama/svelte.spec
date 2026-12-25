// jsdom does not implement innerText. For this test only, approximate it with textContent; the test removes it.
const proto = typeof HTMLElement === 'undefined' ? null : HTMLElement.prototype;
if (proto && !Object.getOwnPropertyDescriptor(proto, 'innerText')) {
	Object.defineProperty(proto, 'innerText', {
		configurable: true,
		get: function innerTextApproximation() {
			return this.textContent;
		},
		set(v) {
			this.textContent = v;
		}
	});
}
