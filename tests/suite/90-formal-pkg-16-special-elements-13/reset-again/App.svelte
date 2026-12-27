<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<p>p</p>{#snippet s1_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}<Effect f={() => f('in-failed', source.b)} /></i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><Pre f={() => f('p', source.b)} /><b>{#if true}{f('t1', source.a, '1')}{/if}</b>{#if is(source.a, '3')}<u>{#if true}{f('t2', source.b)}{/if}</u><Effect f={() => f('e', source.a, '3')} />{/if}{#if true}{f('t3', source.a, '2')}{/if}</svelte:boundary><p>{#if true}{f('rest', source.b)}{/if}</p>
