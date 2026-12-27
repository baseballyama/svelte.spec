<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<p>before</p>{#snippet s1_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}<Effect f={() => f('in-failed', source.a)} /></i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><Pre f={() => f('p', source.a)} /><Effect f={() => f('e', source.b)} /><b>b<Effect f={() => f('in-element', source.a)} />{#if is(source.b, '0')}<Pre f={() => f('in-if', source.b)} />if{/if}</b><svelte:boundary onerror={null} failed={false}><u><Effect f={() => f('in-boundary', source.b)} /></u></svelte:boundary>{#snippet s3_0(error, reset)}<i>inner {str(error)}, reset {number(reset)}<Effect f={() => f('in-inner-failed', source.b)} /></i>{/snippet}<svelte:boundary onerror={handler('inner')} failed={s3_0}>{#if true}{f('t', source.c, '1')}{/if}</svelte:boundary><Effect f={() => f('throws', source.a, '1')} /><Effect f={() => f('not-again', source.a)} /></svelte:boundary><Effect f={() => f('after', source.a)} /><p>after</p>
