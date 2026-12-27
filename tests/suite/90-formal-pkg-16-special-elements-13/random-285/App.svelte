<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#if true}{f('t0', source.c)}{/if}{#snippet s1_0(error, reset)}{str(error)}, reset {number(reset)}<Effect f={() => f('e2', source.c)} />{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}>{#if true}{f('t3', source.c)}{/if}{#if true}{f('t4', source.b, '1')}{/if}</svelte:boundary>{#if true}{f('t5', source.a, '1')}{/if}
