<svelte:options customElement="x-y" accessors immutable />

<script context="module">
	export const a = 1;
</script>

<script>
	let props = $props();
</script>

<button on:click={() => props.a}>a</button>
