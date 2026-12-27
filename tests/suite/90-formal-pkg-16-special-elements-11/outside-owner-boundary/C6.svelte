<script>
	import { f, handler } from './lib.svelte.js';
	import C7 from './C7.svelte';
	let { up, ev } = $props();
	const d0 = $derived(f('d2', {}, up[0]));
</script>

<svelte:boundary onerror={handler('chain-text')}><b>{#if true}{f('t', {}, () => d0)}{/if}</b></svelte:boundary><svelte:boundary onerror={handler('chain-if')}>{#if f('c', { is: 'd:0' }, () => d0)}<u>u</u>{:else}<s>s</s>{/if}</svelte:boundary><svelte:boundary onerror={handler('chain-effect')}><C7 up={[() => d0, up[0]]} ev={ev} /></svelte:boundary>
