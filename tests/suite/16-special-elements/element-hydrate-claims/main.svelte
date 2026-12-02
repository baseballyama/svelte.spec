<script module>
	globalThis.__spec16_connections ??= {};
	if (!customElements.get('spec16-probe')) {
		customElements.define(
			'spec16-probe',
			class extends HTMLElement {
				connectedCallback() {
					globalThis.__spec16_connections[this.id] = (globalThis.__spec16_connections[this.id] ?? 0) + 1;
				}
			}
		);
	}
</script>

<script>
	let tag = $state('div');
	let custom = $state('spec16-probe');
</script>

<svelte:element this={tag} id="parent"><spec16-probe id="child"></spec16-probe></svelte:element>
<svelte:element this={custom} id="custom" />
<button onclick={() => { tag = 'section'; custom = 'aside'; }}>change</button>
