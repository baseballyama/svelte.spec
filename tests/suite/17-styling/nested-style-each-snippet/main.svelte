<script>
	let colors = $state(['red']);
</script>

{#snippet rule(/** @type {string} */ c)}<style>.{c} { color: {c}; }</style>{#if c === 'blue'}<style>.blue { color: blue; }</style>{/if}{/snippet}

<button onclick={() => colors.push('blue')}>add</button>
<button onclick={() => colors.shift()}>shift</button>
<button onclick={() => colors.pop()}>pop</button>
{#each colors as c}<span>{@render rule(c)}</span>{/each}
<p class="red">r</p>
<p class="blue">b</p>
