<script>
	import Even from './Even.svelte';
	let { n } = $props();
</script><i>odd {n}{#if n > 0}<Even n={n - 1} />{/if}</i>