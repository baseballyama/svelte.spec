<script module>
	if (!customElements.get('x-is-static')) {
		class XIsStatic extends HTMLButtonElement {
			connectedCallback() {
				this.dataset.upgraded = 'yes';
			}
		}
		customElements.define('x-is-static', XIsStatic, { extends: 'button' });
	}
</script>

<script>
	let rest = { title: 't' };
</script>

<button is="x-is-static">a</button>
<button is="x-is-static" {...rest}>b</button>
