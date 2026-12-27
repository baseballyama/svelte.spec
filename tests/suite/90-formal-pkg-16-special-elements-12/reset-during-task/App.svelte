<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<p>before</p>{#snippet s1_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}{#if true}{f('v', source.b, '1')}{/if}<Effect f={() => f('in-failed', source.c)} /></i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><b>{#if true}{f('t1', source.a, '1')}{/if}</b><Pre f={() => f('p', source.c)} /></svelte:boundary><p>after</p>
