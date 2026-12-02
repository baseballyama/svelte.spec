<script>
	let show = $state(false);
	let tag = $state('h1');
	function foo() {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<svelte:element this={tag} transition:foo>x</svelte:element>
{/if}
