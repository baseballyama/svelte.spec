<script>
	import C35 from './C35.svelte';
	import C36 from './C36.svelte';
	let { s } = $props();
</script>

<svelte:head>
	<C35 {s} />
</svelte:head>
{#key s.v4}
	{#if s.v1}
		<p title="n53"></p>
		<p title="n54"></p>
	{:else}
		<p title="n55"></p>
	{/if}
	<div title="n56">
		<p title="n57"></p>
	</div>
{/key}
<C36 {s} />
