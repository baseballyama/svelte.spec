if (typeof customElements !== 'undefined' && !customElements.get('ce-t-data-update')) {
	customElements.define(
		'ce-t-data-update',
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
