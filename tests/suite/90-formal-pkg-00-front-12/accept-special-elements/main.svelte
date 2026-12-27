<svelte:options runes />
<script>
	let y = $state(0), tag = $state("p");
</script>

<svelte:window bind:scrollY={y} onkeydown={() => {}} />
<svelte:document onclick={() => {}} />
<svelte:body onclick={() => {}} />
<svelte:head><title>a {y}</title><meta name="a" content="b" /></svelte:head>
<svelte:element this={tag}>x</svelte:element>
<svelte:boundary onerror={() => {}}>a{#snippet failed(e)}{e}{/snippet}</svelte:boundary>
