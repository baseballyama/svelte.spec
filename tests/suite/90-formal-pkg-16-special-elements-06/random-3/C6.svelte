<script>
	let { s, k } = $props();
</script>

{#if s.v1}
	<p title="n16"></p>
{:else}
	<p title="n17"></p>
	<p title="n18"></p>
{/if}
<svelte:head>
	{#key s.v4}
		<meta name="n21" />
		<meta name="n22" />
		<title>n25 {'l'}</title>
	{/key}
	{#if s.v1}
		<meta name="n23" />
		<meta name="n24" />
		<title>n26 {s.v0 ? s.v7 : s.v7}</title>
	{/if}
</svelte:head>
<div title="n19">
	<p title="n20"></p>
</div>
