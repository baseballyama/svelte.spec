<script>
	let v = $state('a');
	let show = $state(true);
	let key = $state(0);
</script>

{#snippet field()}
	<input class="snippet" bind:value={v} />
{/snippet}

{#if show}
	<input class="if" bind:value={v} />
	{@render field()}
{/if}
{#key key}
	<input class="key" bind:value={v} />
{/key}
<button onclick={() => (show = !show)}>toggle</button>
<button onclick={() => (v = 'b')}>b</button>
<button onclick={() => key++}>key</button>
<output>{v}</output>
