<script>
	let visible = $state(false);

	function foo() {
		return {
			duration: 100,
			css: (t) => `scale: ${t}`,
			tick: (t) => console.log(`tick ${t}`)
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<div transition:foo onintroend={() => console.log('introend')}></div>
{/if}
