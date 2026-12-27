<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>outer {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('outer')} failed={s1_0}>{#snippet s2_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('inner')} failed={s2_0}>{#if true}{f('t1', source.a, '1')}{/if}</svelte:boundary>{#if true}{f('t2', source.a, '1')}{/if}</svelte:boundary>{#snippet s3_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('around')} failed={s3_0}>{#if is(source.b, '0')}{#snippet s4_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s4_0}>{#if true}{f('u1', source.a, '1')}{/if}</svelte:boundary>{#snippet s5_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s5_0}><Effect f={() => f('u2', source.a, '1')} /></svelte:boundary><Effect f={() => f('e', source.a)} />{/if}<p>{#if true}{f('rest', source.b)}{/if}</p></svelte:boundary>
