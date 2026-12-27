<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
</script>

{#if is(source.b, '0')}{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}>{#if true}{f('t1', source.a, '1')}{/if}</svelte:boundary>{/if}{#snippet s2_0(error, reset)}<i>around {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('around')} failed={s2_0}>{#snippet s3_0(error, reset)}<i>two {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s3_0}>{#if true}{f('t2', source.a, '1')}{/if}</svelte:boundary><b>{#if true}{f('u', source.c, '1')}{/if}</b></svelte:boundary><p>{#if true}{f('rest', source.b)}{/if}</p>
