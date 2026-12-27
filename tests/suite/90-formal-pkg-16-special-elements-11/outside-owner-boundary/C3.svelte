<script>
	import { f, handler, source } from './lib.svelte.js';
	import C4 from './C4.svelte';
	let { up, ev } = $props();
	const d0 = $derived(f('d', { boom: [0, '1', 'd!'] }, () => source.a));
</script>

<svelte:boundary onerror={handler('runs-text')}><b>{#if true}{f('t', {}, () => source.a, () => d0)}{/if}</b></svelte:boundary><svelte:boundary onerror={handler('runs-if')}>{#if f('c', { is: 'd:0' }, () => source.a, () => d0)}<u>u</u>{:else}<s>s</s>{/if}</svelte:boundary><svelte:boundary onerror={handler('runs-effect')}><C4 up={[() => d0]} ev={ev} /></svelte:boundary>
