<script>
	import { f, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}{str(error)}, reset {number(reset)}{#if true}{f('t0', source.c)}{/if}{#if true}{f('t1', source.c)}{/if}{#if true}{f('t2', source.a, '2')}{/if}{/snippet}{#snippet s1_1(error, reset)}{str(error)}, reset {number(reset)}<Effect f={() => f('e3', source.a)} />{/snippet}<svelte:boundary onerror={null} failed={s1_0}>l4{#if true}{f('t5', source.c)}{/if}</svelte:boundary><Pre f={() => f('p6', source.c)} /><Effect f={() => f('e7', source.c)} />
