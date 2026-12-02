<script>
	import { onMount } from 'svelte';

	class LateElement extends HTMLElement {
		set property(value) {
			this.textContent = typeof value + '|' + JSON.stringify(value);
		}
	}

	onMount(() => {
		if (!customElements.get('ce-t-defined-later')) {
			customElements.define('ce-t-defined-later', LateElement);
		}
	});

	let property = $state();
</script>

<button onclick={() => (property = { foo: 'bar' })}>Update</button>
<ce-t-defined-later {property}></ce-t-defined-later>
{#if property}
	<ce-t-defined-later {property}></ce-t-defined-later>
{/if}
