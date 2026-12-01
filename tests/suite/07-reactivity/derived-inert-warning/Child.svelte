<script>
	import { shared } from './shared.svelte.js';
	let { register } = $props();
	let doubled = $derived(shared.count * 2);
	register(() => doubled);
</script>

<p>{doubled}</p>
