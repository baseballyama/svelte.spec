class CamelSetter extends HTMLElement {
	calls = [];
	set camelBar(v) {
		this.calls.push(v);
	}
	get camelBar() {
		return this.calls.at(-1);
	}
}
customElements.define('ce-t-spread-camel', CamelSetter);
