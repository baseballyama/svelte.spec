<script>
	import { f, handler, source } from './lib.svelte.js';
	import C2 from './C2.svelte';
	let { up, ev } = $props();
	const d0 = $derived(f('d', { boom: [0, '1', 'd!'] }, () => source.a));
</script>

<p>{#if true}{f('p', {}, () => source.b)}{/if}</p><svelte:boundary onerror={handler('r-text')}><b>{#if true}{f('t', {}, () => source.b, () => d0)}{/if}</b></svelte:boundary><svelte:boundary onerror={handler('r-if')}>{#if f('c', { is: 'd:0' }, () => source.b, () => d0)}<u>u</u>{:else}<s>s</s>{/if}</svelte:boundary><svelte:boundary onerror={handler('r-effect')}><C2 up={[() => d0]} ev={ev} /></svelte:boundary>
