class Defined extends HTMLElement {
	calls = [];
	set value(v) {
		this.calls.push(v);
	}
	get value() {
		return this.calls.at(-1);
	}
}
customElements.define('ce-t-spread-def', Defined);
