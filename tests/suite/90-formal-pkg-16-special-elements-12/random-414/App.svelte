<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
</script>

{#if true}{f('t0', source.b)}{/if}{#if true}{f('t1', source.b, '2')}{/if}{#snippet s1_0(error, reset)}{str(error)}, reset {number(reset)}<Pre f={() => f('p3', source.c)} />{#if true}{f('t4', source.a, '2')}{/if}{/snippet}{#snippet s1_1(error, reset)}{str(error)}, reset {number(reset)}{str(error)}, reset {number(reset)}{/snippet}<svelte:boundary onerror={handler('h2', { set: { a: '1' } })} failed={s1_0}>{#if true}{f('t5', source.b, '2')}{/if}</svelte:boundary>
