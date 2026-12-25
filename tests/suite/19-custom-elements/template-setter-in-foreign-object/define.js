export function define() {
	if (typeof customElements === 'undefined' || customElements.get('setter-in-foreign')) return;
	customElements.define(
		'setter-in-foreign',
		class extends HTMLElement {
			set data(v) {
				this.received = v;
			}
		}
	);
}
