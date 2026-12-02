<script>
	let tag = $state('div');
	let active = $state(false);

	/** @param {string} c */
	function cn(c) {
		return c;
	}
</script>

<button onclick={() => (active = !active)}>active</button>
<button onclick={() => (tag = 'span')}>tag</button>
<svelte:element this={tag} data-n="1"></svelte:element>
<svelte:element this={tag} data-n="2" class="red"></svelte:element>
<svelte:element this={tag} data-n="3" class:active></svelte:element>
<svelte:element this={tag} data-n="4" class="red" class:active></svelte:element>
<svelte:element this={tag} data-n="5" class={cn('blue')}></svelte:element>
<svelte:element this={tag} data-n="6" class={cn('blue')} class:active></svelte:element>
<i class="probe"></i>

<style>
	.red { color: red; }
	.probe { outline-style: dotted; }
</style>
