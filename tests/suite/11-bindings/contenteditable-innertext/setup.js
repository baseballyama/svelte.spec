// jsdom does not implement innerText. For this test only, approximate it with textContent.
// The test removes the approximation when it finishes.
export const proto = typeof HTMLElement === 'undefined' ? null : HTMLElement.prototype;
export const installed = proto !== null && !Object.getOwnPropertyDescriptor(proto, 'innerText');

if (installed) {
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
