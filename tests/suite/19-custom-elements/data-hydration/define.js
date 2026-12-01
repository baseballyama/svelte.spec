if (typeof customElements !== 'undefined' && !customElements.get('ce-t-data-hydration')) {
	customElements.define(
		'ce-t-data-hydration',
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
