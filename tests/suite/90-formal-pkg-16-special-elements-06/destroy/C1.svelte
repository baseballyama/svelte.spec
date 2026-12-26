<script>
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	let { s } = $props();
</script>

<p title="t1"></p>
<svelte:head>
	<meta name="p1" />
	<C2 {s} />
</svelte:head>
<C3 {s} />
