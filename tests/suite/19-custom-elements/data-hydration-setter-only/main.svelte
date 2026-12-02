<script module>
	if (!customElements.get('ce-t-setter-only')) {
		customElements.define(
			'ce-t-setter-only',
			class extends HTMLElement {
				set prop(n) {
					this.value = n;
				}

				get prop() {
					throw new Error('This value is not gettable');
				}
			}
		);
	}
</script>

<ce-t-setter-only prop="8"></ce-t-setter-only>
