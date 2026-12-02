<script>
	let visible = $state(true);

	function foo(node) {
		return { duration: 100, tick: (t) => console.log(`tick ${t}`) };
	}
</script>

<button onclick={() => (visible = false)}>hide</button>
{#if visible}
	<div transition:foo onoutroend={() => console.log('outroend')}>destroy me</div>
{/if}
