<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<svelte:boundary onerror={handler('h1')} failed={false}><b>{#if true}{f('t1', source.a, '0')}{/if}</b><Effect f={() => f('e1', source.a)} /><Pre f={() => f('p1', source.a)} /></svelte:boundary><p>p</p>{#snippet s2_0(error, reset)}<i>two {str(error)}, reset {number(reset)}<Effect f={() => f('e', source.b)} /></i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s2_0}><u>{#if true}{f('t2', source.b)}{/if}</u><Pre f={() => f('p2', source.a, '0')} /></svelte:boundary>
