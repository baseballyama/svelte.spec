<script lang="ts">
	let tag = $state('div');
	let active = $state(false);
	function cn(name: string) {
		return name;
	}
</script>

<button onclick={() => (active = !active)}>active</button>
<button onclick={() => (tag = 'span')}>tag</button>
<svelte:element this={tag} class="red" class:active></svelte:element>
<svelte:element this={tag} class={cn('blue')} class:active></svelte:element>

<style>
	.red {
		color: red;
	}
</style>
