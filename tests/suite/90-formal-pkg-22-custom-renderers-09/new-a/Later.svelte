<svelte:options customRenderer="./a.js" />
<script>
	import { cat, log } from './record.js';
	let { q } = $props();
	let m = $state(q);
	log(cat('later ', q));
	$effect(() => log(cat('q ', q)));
</script>
<i>{q}{m}</i>
