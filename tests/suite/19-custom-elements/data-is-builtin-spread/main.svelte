<script module>
	if (!customElements.get('ce-t-x-button')) {
		class XButton extends HTMLButtonElement {
			connectedCallback() {
				this.addEventListener('click', () => console.log('works'));
			}
		}

		customElements.define('ce-t-x-button', XButton, { extends: 'button' });
	}
</script>

<script>
	let { ...props } = $props();
</script>

<button is="ce-t-x-button">click me</button>
<button {...props} is="ce-t-x-button">click me</button>
