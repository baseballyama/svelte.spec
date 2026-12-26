if (typeof customElements !== 'undefined' && !customElements.get('ce-t-is-empty')) {
	customElements.define(
		'ce-t-is-empty',
		class extends HTMLElement {
			set foo(value) {
				(this.calls ??= []).push(['foo', value]);
			}
		}
	);
}
