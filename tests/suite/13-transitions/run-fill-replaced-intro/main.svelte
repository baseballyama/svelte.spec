<script>
	let show = $state(false);
	function t() {
		return (options) => ({
			delay: options.direction === 'out' ? 100 : 0,
			duration: 100,
			css: (t) => `opacity: ${t / 2}`
		});
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}<p transition:t>x</p>{/if}
