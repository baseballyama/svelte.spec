if (typeof customElements !== 'undefined' && !customElements.get('ce-t-setter-names')) {
	customElements.define(
		'ce-t-setter-names',
		class extends HTMLElement {
			calls = [];
			set innerHTML(value) {
				this.calls.push(value);
			}
			get innerHTML() {
				return '';
			}
		}
	);
}
