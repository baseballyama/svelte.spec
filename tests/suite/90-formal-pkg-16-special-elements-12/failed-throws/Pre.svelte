<script>
	import { run } from './lib.svelte.js';
	let { f } = $props();
	$effect.pre(() => run(f));
</script>
