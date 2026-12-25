<svelte:options runes accessors immutable />

<script>
	let p = $state(1);
	export { p as q };
</script>

<button onclick={() => (p = 4)}>assign</button>
<p>{p}</p>
