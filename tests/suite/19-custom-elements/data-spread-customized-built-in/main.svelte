<script module>
	if (typeof customElements !== 'undefined' && !customElements.get('fancy-spread-button')) {
		customElements.define(
			'fancy-spread-button',
			class extends HTMLButtonElement {
				set label(value) {
					this.textContent = value;
				}
			},
			{ extends: 'button' }
		);
	}
</script>

<button is="fancy-spread-button" label="attribute"></button>
<button is="fancy-spread-button" {...{ label: 'spread' }}></button>
