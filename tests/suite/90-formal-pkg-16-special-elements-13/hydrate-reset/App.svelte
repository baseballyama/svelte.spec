<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<p>before</p>{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}<Pre f={() => f('pre-failed', source.b)} />{#if is(source.c, '1')}<Effect f={() => f('in-failed', source.b)} />{/if}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}><Pre f={() => f('pre', source.a)} /><b>{#if true}{f('t1', source.a, '1')}{/if}</b><Effect f={() => f('e1', source.b, '1')} /></svelte:boundary><div>{#snippet s2_0(error, reset)}<i>two {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s2_0}><u>{#if true}{f('t2', source.a, '1')}{/if}</u></svelte:boundary></div>{#snippet s3_0(error, reset)}<i>three {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h3')} failed={s3_0}><s>{#if true}{f('t3', source.b, '1')}{/if}</s></svelte:boundary>
