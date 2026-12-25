<svelte:options runes={true} />

<script>
	let v, w, u;
</script>

<p bind:this={v}>{v}</p>
<p bind:this={u}></p>
<input bind:value={w} />
