<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
</script>

{#snippet s1_0(error, reset)}<i>around {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('around')} failed={s1_0}><p>p</p><svelte:boundary onerror={null} failed={false}>{#snippet s3_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s3_0}><b>{#if true}{f('t1', source.a, '1')}{/if}</b></svelte:boundary></svelte:boundary></svelte:boundary>{#snippet s4_0(error, reset)}<i>two {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s4_0}><u>{#if true}{f('t2', source.b, '1')}{/if}</u></svelte:boundary><p>{#if true}{f('rest', source.c)}{/if}</p>
