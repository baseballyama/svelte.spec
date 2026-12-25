<script>

	const components = { Late: async () => (await import('./Late.svelte')).default };

	let Shown = $state.raw(null);
	export async function show(name) {
		Shown = await components[name]();
	}
</script>

<div data-n="a" onclick={() => console.log('a')}>
	<div data-n="b" onclick={() => console.log('b')}>b</div>
</div>
{#if Shown}
	<Shown />
{/if}
