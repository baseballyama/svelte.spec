if (typeof customElements !== 'undefined' && !customElements.get('ce-t-data-event-attr')) {
	customElements.define(
		'ce-t-data-event-attr',
		class extends HTMLElement {
			set onfoo(value) {
				(this.calls ??= []).push(value);
			}
			get onfoo() {
				return this.calls?.at(-1);
			}
		}
	);
}
