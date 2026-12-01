if (typeof customElements !== 'undefined' && !customElements.get('ce-t-data-no-setter')) {
	customElements.define(
		'ce-t-data-no-setter',
		class extends HTMLElement {}
	);
}
