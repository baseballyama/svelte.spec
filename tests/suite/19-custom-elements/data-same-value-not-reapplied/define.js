if (typeof customElements !== 'undefined' && !customElements.get('ce-t-same-value')) {
	customElements.define(
		'ce-t-same-value',
		class extends HTMLElement {
			set foo(value) {
				(this.calls ??= []).push(['foo', value]);
			}
		}
	);
}
