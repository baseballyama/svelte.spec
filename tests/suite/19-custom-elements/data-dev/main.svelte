<script module>
	if (!customElements.get('ce-t-data-dev')) {
		customElements.define(
			'ce-t-data-dev',
			class extends HTMLElement {
				set foo(value) {
					(this.calls ??= []).push(value);
				}
			}
		);
	}
</script>

<script>
	let value = $state({ n: 0 });
</script>

<ce-t-data-dev foo={value} bar={value}></ce-t-data-dev>
<ce-t-data-dev-undefined obj={value} str="s"></ce-t-data-dev-undefined>
<button onclick={() => (value = { n: 1 })}>update</button>
