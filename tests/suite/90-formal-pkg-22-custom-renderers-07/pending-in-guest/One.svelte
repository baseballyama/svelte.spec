<svelte:options customRenderer="./a.js" />
<script>
	import Two from './Two.svelte';
	let { p, q } = $props();
</script>
one<p>{await p}</p><svelte:boundary><Two q={q} />{#snippet pending()}<inner></inner>{/snippet}</svelte:boundary>
