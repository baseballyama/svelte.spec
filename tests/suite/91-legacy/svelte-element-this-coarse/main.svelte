<script>
	export let emphasis = false;
	let i = 0;
	function tag(e) {
		console.log('tag ' + e);
		return e ? 'b' : 'i';
	}
</script>

<svelte:element this={tag(emphasis)}>x</svelte:element>
<button class="i" on:click={() => (i += 1)}>{i}</button>
<button class="e" on:click={() => (emphasis = true)}>e</button>
