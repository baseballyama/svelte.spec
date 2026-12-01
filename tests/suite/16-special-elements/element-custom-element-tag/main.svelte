<script>
	class XProbe extends HTMLElement {
		set data(value) {
			this.textContent = 'prop ' + JSON.stringify(value);
		}
	}
	if (!customElements.get('x-spec-probe')) customElements.define('x-spec-probe', XProbe);

	let tag = $state('x-spec-probe');
</script>

<button onclick={() => (tag = 'div')}>div</button>
<output><svelte:element this={tag} data={{ a: 1 }} /></output>
