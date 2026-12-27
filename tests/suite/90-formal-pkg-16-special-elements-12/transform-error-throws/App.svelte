<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
</script>

{#snippet s1_0(error, reset)}<i>A {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('a1')} failed={s1_0}>{#snippet s2_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('a2')} failed={s2_0}><svelte:boundary onerror={false} failed={false}>{#snippet s4_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s4_0}>{#if true}{f('t', source.a, '1')}{/if}</svelte:boundary></svelte:boundary></svelte:boundary></svelte:boundary>{#snippet s5_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('b1')} failed={s5_0}>{#if true}{f('u', source.b, '1')}{/if}</svelte:boundary>
