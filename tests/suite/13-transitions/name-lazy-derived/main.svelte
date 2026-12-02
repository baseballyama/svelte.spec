<script>
	function one() {
		console.log('one');
		return { tick() {} };
	}

	function two() {
		console.log('two');
		return { tick() {} };
	}

	let show = $state(false);
	let swap = $state(false);
	const t = $derived(swap ? one : two);
</script>

<button onclick={() => (show = !show)}>show</button>
<button onclick={() => (swap = !swap)}>swap</button>

{#if show}<div transition:t></div>{/if}
