<script>
	let show = $state(true);
	let count = $state(0);
	function fade() {
		return { duration: 100, css: (t) => 'opacity: ' + t };
	}
</script>

{#if show}
	<p out:fade>{(console.log('render ' + count), count)}</p>
{/if}
<button onclick={() => (show = false)}>hide</button>
<button onclick={() => (show = true)}>show</button>
<button onclick={() => count++}>inc</button>
