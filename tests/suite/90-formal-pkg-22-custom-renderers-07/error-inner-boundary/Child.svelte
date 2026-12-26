<svelte:options customRenderer="./a.js" />
<script>
	import Inner from './Inner.svelte';
	import { oops } from './record.js';
	let { a, b } = $props();
</script>
child<svelte:boundary><Inner a={a} />{#snippet failed(error)}inner <b>{error.message}</b>{/snippet}</svelte:boundary>{oops(b, 'b')}
