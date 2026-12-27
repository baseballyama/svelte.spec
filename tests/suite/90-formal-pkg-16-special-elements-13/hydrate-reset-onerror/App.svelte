<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}><b>{#if true}{f('t1', source.a, '1')}{/if}</b></svelte:boundary>{#if is(source.b, '0')}{#snippet s2_0(error, reset)}<i>two {str(error)}, reset {number(reset)}{#if is(source.c, '1')}<Effect f={() => f('in-failed', source.c)} />{/if}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s2_0}><u>{#if true}{f('t2', source.a, '1')}{/if}</u></svelte:boundary>{/if}<p>{#if true}{f('rest', source.b)}{/if}</p>
