if (typeof customElements !== 'undefined' && !customElements.get('ce-t-spread-nullish-button')) {
	customElements.define(
		'ce-t-spread-nullish-button',
		class extends HTMLButtonElement {
			set foo(value) {
				(this.calls ??= []).push(['foo', value]);
			}
		},
		{ extends: 'button' }
	);
}
