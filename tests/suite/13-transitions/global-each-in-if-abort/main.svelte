<script>
	let array = $state(['a']);
	let visible = $state(true);

	function slide(_) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = false)}>hide</button>
<button onclick={() => { visible = true; array = ['a', 'b', 'c']; }}>show</button>

{#if visible}
	{#each array as item}
		<div transition:slide|global>{item}</div>
	{/each}
{/if}
{#if !visible}{:else}
	{#each array as item}
		<div transition:slide|global>{item}</div>
	{/each}
{/if}
