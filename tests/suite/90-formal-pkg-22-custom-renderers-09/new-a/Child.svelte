<svelte:options customRenderer="./a.js" />
<script>
	import { cat, log } from './record.js';
	let { q } = $props();
	$effect(() => log(cat('child ', q)));
</script>
<c>{q}</c>
