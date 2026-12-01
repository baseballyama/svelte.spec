if (typeof customElements !== 'undefined' && !customElements.get('ce-t-data-setter')) {
	customElements.define(
		'ce-t-data-setter',
		class extends HTMLElement {
			set foo(value) {
				(this.calls ??= []).push(value);
			}
			get foo() {
				return this.calls?.at(-1);
			}
		}
	);
}
