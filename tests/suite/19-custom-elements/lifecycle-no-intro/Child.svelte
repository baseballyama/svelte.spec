<svelte:options customElement="ce-t-no-intro" />

<script>
	let show = $state(false);

	function t(node, name) {
		console.log('intro ' + name);
		return { duration: 0 };
	}
</script>

<p in:t|global={'p'}>p</p>
<button onclick={() => (show = true)}>show</button>
{#if show}<span in:t={'span'}>span</span>{/if}
