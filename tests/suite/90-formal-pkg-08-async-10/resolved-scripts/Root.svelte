<script>
	import Child from './Child.svelte';
	let { q } = $props();
</script>

{#if true}{@const x = await q('c')}<b>{x}</b> {x}{await q('t')}{/if}<Child {q} /><b>{await q('t')}</b>
