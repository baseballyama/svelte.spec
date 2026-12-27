<script>
	import { run } from './lib.svelte.js';
	let { f } = $props();
	$effect(() => run(f));
</script>
