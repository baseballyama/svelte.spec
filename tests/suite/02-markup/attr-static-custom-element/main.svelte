<script module>
	if (typeof customElements !== 'undefined' && !customElements.get('attr-static-ce')) {
		customElements.define(
			'attr-static-ce',
			class extends HTMLElement {
				set foo(v) {
					this.seen = v;
				}
			}
		);
	}
</script>

<attr-static-ce foo="x" bar="y"></attr-static-ce>
