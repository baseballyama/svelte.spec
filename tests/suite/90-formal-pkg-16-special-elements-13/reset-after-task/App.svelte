<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

<p>before</p>{#snippet s1_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}{#if true}{f('s', source.b, '1')}{/if}<Effect f={() => f('in-failed', source.c)} /></i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><b>{#if true}{f('t', source.a, '1')}{/if}</b><Effect f={() => f('e', source.c)} /></svelte:boundary><p>{#if true}{f('after', source.c)}{/if}</p>
