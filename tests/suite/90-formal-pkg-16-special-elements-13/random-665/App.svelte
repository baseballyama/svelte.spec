<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<Pre f={() => f('p0', source.b, '2')} />l1<u>{#if true}{f('t2', source.b)}{/if}{#snippet s1_0(error, reset)}{str(error)}, reset {number(reset)}<Effect f={() => f('e4', source.c)} /><Effect f={() => f('e5', source.b)} />{#if true}{f('t6', source.b, '3')}{/if}{/snippet}<svelte:boundary onerror={handler('h3')} failed={s1_0}>{#snippet s2_0(error, reset)}{str(error)}, reset {number(reset)}{#if true}{f('t7', source.c)}{/if}{/snippet}<svelte:boundary onerror={null} failed={s2_0}>{#snippet s3_0(error, reset)}{str(error)}, reset {number(reset)}{#if true}{f('t9', source.a)}{/if}{#if true}{f('t10', source.b)}{/if}{/snippet}<svelte:boundary onerror={handler('h8')} failed={s3_0}><Effect f={() => f('e11', source.a, '2')} />l12</svelte:boundary>l13</svelte:boundary>{#if true}{f('t14', source.a)}{/if}<Effect f={() => f('e15', source.a)} /></svelte:boundary>l16</u>
