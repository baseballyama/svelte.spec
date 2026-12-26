<script>
	import C2 from './C2.svelte';
	let { s } = $props();
</script>

<C2 {s} />
<svelte:head>
	<title>C{s.v2}</title>
	<meta name="c" />
</svelte:head>
<p title="p"></p>
