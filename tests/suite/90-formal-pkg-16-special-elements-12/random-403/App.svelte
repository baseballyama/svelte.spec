<script>
	import { f, handler, is, number, plain, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

{#if true}{f('t0', source.b, '2')}{/if}{#if is(source.b, '0')}{#snippet s1_0(error, reset)}{str(error)}, reset {number(reset)}{str(error)}, reset {number(reset)}<Pre f={() => f('p2', source.b, '3')} />{/snippet}{#snippet s1_1(error, reset)}{str(error)}, reset {number(reset)}<u><Pre f={() => f('p3', source.b, '2')} /><Pre f={() => f('p4', source.c)} /><u>{#if true}{f('t5', source.c)}{/if}{#if true}{f('t6', source.a)}{/if}{#if true}{f('t7', source.a)}{/if}</u></u>{/snippet}<svelte:boundary onerror={handler('h1')} failed={plain.y === '0' ? s1_0 : s1_0}><Effect f={() => f('e8', source.c, '3')} /><Pre f={() => f('p9', source.c)} /></svelte:boundary>{/if}l10
