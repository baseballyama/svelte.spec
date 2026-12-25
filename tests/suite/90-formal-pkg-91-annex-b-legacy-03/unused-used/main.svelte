<script>
	export let a, b, c, d, e, f, g = f;
	$: console.debug(a);
	function h() {
		return b;
	}
	c = 1;
</script>

{d}
<input bind:value={e} />
<p title={g} on:click={h}></p>
