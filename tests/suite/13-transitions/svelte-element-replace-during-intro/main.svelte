<script>
	let tag = $state('h1');
	let visible = $state(false);

	function foo() {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>visible</button>
<button onclick={() => (tag = 'h2')}>h2</button>

{#if visible}
	<svelte:element this={tag} transition:foo|global></svelte:element>
{/if}
