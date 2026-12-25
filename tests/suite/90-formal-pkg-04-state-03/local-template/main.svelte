<script>
	let v = $state(0);
	v = 1;
	const act = (node, x) => x;
</script>

{v}{@html v}
<p title={v} class="a {v}" style:color={v} class:a={v} use:act={v} {@attach () => v} {...{ v }}>x</p>
{#if v}{@const c = v}{c}{/if}
{#each [v] as x (x)}{x + v}{/each}
{#key v}{v}{/key}
{#await v then x}{x}{/await}
{#snippet s(x = v)}{x}{/snippet}
{@render s(v)}
<button onclick={() => console.log(v)}>x</button>
