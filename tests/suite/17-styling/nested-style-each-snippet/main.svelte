<script>
	let colors = $state(['red']);
</script>

{#snippet rule(/** @type {string} */ c)}<style>.{c} { color: {c}; }</style>{/snippet}

<button onclick={() => colors.push('blue')}>add</button>
<button onclick={() => colors.shift()}>remove</button>
{#each colors as c}<span>{@render rule(c)}</span>{/each}
<p class="red">r</p>
<p class="blue">b</p>
