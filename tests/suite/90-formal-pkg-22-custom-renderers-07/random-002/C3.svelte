<svelte:options customRenderer="./z.js" />
<script>
	import { caught } from './record.js';
	let { s, t, b, c, l, e, f, children } = $props();
</script>
{@render children()}<svelte:boundary onerror={caught}>{t}{#snippet failed(error)}failed {error.message}{s}v4{/snippet}</svelte:boundary><svelte:boundary onerror={caught}>{s}{t}{s}</svelte:boundary>
