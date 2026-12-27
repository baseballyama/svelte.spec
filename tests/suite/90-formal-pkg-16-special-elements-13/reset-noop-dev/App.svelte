<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}<Effect f={() => f('in-failed', source.c)} /></i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><b>{#if true}{f('t', source.a, '1')}{/if}</b><Effect f={() => f('e', source.b)} /></svelte:boundary><p>{#if true}{f('rest', source.b)}{/if}</p>
