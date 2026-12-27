<script>
	import { f, handler, number, plain, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}{#if true}{f('s', source.b, '1')}{/if}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><b>{#if true}{f('t', source.c)}{/if}</b><Pre f={() => f('p', plain.x, '1')} /><Effect f={() => f('e', source.c, '1')} /></svelte:boundary><p>{#if true}{f('after', source.c)}{/if}</p>
