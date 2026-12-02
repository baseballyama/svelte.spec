<svelte:options css="injected" />

<script>
	export let on = false;
</script>

<button on:click={() => (on = !on)}>toggle</button>
{#if on}<p class="x">x</p>{/if}

<style>
	.x { color: red; }
</style>
