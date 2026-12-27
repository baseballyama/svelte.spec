<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<p>before</p><Effect f={() => f('outside', source.b)} />{#snippet s1_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}<Pre f={() => f('pre-failed', source.b)} /><Effect f={() => f('in-failed', source.b)} />{#if is(source.a, '1')}<u>{#if true}{f('t', source.b)}{/if}</u>{/if}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><b>{#if true}{f('t1', source.a, '1')}{/if}<Pre f={() => f('pre', source.a)} /></b><Effect f={() => f('e', source.b)} />{#if is(source.b, '0')}<q>{#if true}{f('zero', source.b)}{/if}</q><Effect f={() => f('in-if', source.b)} />{/if}{#snippet s2_0(error, reset)}<i>inner {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('inner')} failed={s2_0}><s>{#if true}{f('t2', source.b, '1')}{/if}</s></svelte:boundary></svelte:boundary><p>{#if true}{f('after', source.a)}{/if}</p>
