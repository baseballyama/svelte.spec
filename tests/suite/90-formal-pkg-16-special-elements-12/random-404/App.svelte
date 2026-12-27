<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}{str(error)}, reset {number(reset)}{#if is(source.c, '0')}{#snippet s2_0(error, reset)}{str(error)}, reset {number(reset)}{#if true}{f('t1', source.a)}{/if}{#if true}{f('t2', source.a, '3')}{/if}{/snippet}{#snippet s2_1(error, reset)}{str(error)}, reset {number(reset)}{#if true}{f('t3', source.a)}{/if}{#if true}{f('t4', source.c)}{/if}{#if true}{f('t5', source.a)}{/if}{/snippet}<svelte:boundary onerror={null} failed={''}>{str(error)}, reset {number(reset)}{#if true}{f('t6', source.c)}{/if}{#if true}{f('t7', source.c)}{/if}</svelte:boundary>{/if}{str(error)}, reset {number(reset)}{/snippet}{#snippet s1_1(error, reset)}{str(error)}, reset {number(reset)}{#if true}{f('t8', source.c, '2')}{/if}{#if is(source.a, '0')}<b><Effect f={() => f('e9', source.c)} /><s>{#if true}{f('t10', source.b)}{/if}{#if true}{f('t11', source.c)}{/if}</s></b>{/if}{/snippet}<svelte:boundary onerror={handler('h0')} failed={''}>l12{#if true}{f('t13', source.b)}{/if}<Effect f={() => f('e14', source.c, '3')} /></svelte:boundary><u>{#if true}{f('t15', source.b)}{/if}<Pre f={() => f('p16', source.b)} /></u><Pre f={() => f('p17', source.c)} />
