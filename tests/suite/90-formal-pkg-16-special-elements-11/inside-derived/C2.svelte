<script>
	import { f, handler } from './lib.svelte.js';
	let { up, ev } = $props();
	const d0 = $derived(f('e', { boom: ['e!'] }));
</script>

<svelte:boundary onerror={handler('reader')}>{#if true}{f('u', {}, () => d0)}{/if}</svelte:boundary><p>p</p>
