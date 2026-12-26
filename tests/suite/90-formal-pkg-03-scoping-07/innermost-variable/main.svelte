<script module>
	let x = 'module';
	const module = () => x;
</script>

<script>
	let x = $state('instance');
	const instance = () => x;
	const nested = (x) => { const y = () => x; x = x + '?'; return y(); };
</script>

<p>{x} {module()} {instance()} {nested('argument')}</p>
{#each ['item 0', 'item 1'] as x, i}
	<button onclick={() => console.log(i + ' ' + x + ' ' + instance())}>{x}</button>
	{#if i === 1}
		{@const x = 'const ' + i}
		<button onclick={() => console.log(x)}>{x}</button>
	{/if}
{:else}
	{x}
{/each}
{#snippet s(x)}
	<button onclick={() => console.log(x)}>{x}</button>
	<div>{let x = $state('declaration')}<button onclick={() => (x += '!')}>{x}</button></div>
{/snippet}
{@render s('argument of ' + x)}
<button onclick={() => (x += '!')}>{x}</button>
