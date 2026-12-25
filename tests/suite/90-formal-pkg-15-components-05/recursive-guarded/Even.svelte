<script>
	import Odd from './Odd.svelte';
	let { n } = $props();
</script><b>even {n}{#if n > 0}<Odd n={n - 1} />{/if}</b>