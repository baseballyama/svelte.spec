if (typeof customElements !== 'undefined' && !customElements.get('ce-t-spread-default')) {
	customElements.define(
		'ce-t-spread-default',
		class extends HTMLElement {
			set foo(value) {
				(this.calls ??= []).push(['foo', value]);
			}
		}
	);
}
