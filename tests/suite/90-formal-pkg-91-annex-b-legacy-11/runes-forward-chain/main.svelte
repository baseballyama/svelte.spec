<svelte:options runes={true} />

<script>
	import A from './A.svelte';
</script>

<A><svelte:fragment slot="one" let:v><b>{v}</b></svelte:fragment></A>
