// jsdom does not implement the inert IDL attribute. installInert() installs one that reflects the
// inert content attribute, as HTML specifies, so that the test runs in a host that implements
// inert (Annex E leaves the value in other hosts implementation-defined). uninstallInert()
// removes it again; it may be called from another copy of this module.

const MARK = Symbol.for('conformance-suite.inert-polyfill');

export function installInert() {
	if (typeof HTMLElement === 'undefined' || 'inert' in HTMLElement.prototype) return;
	Object.defineProperty(HTMLElement.prototype, 'inert', {
		configurable: true,
		get() {
			return this.hasAttribute('inert');
		},
		set(value) {
			this.toggleAttribute('inert', !!value);
		}
	});
	/** @type {any} */ (HTMLElement.prototype)[MARK] = true;
}

export function uninstallInert() {
	if (typeof HTMLElement === 'undefined') return;
	const proto = /** @type {any} */ (HTMLElement.prototype);
	if (!proto[MARK]) return;
	delete proto.inert;
	delete proto[MARK];
}
