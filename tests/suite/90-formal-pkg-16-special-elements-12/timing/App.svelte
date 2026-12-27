<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<p>p</p>{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}><b>{#if true}{f('t1', source.a)}{/if}</b><Pre f={() => f('p1', source.a)} />{#if true}{f('t2', source.a, '0')}{/if}</svelte:boundary><Pre f={() => f('between', source.a)} />{#snippet s2_0(error, reset)}<i>two {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s2_0}>{#if true}{f('t3', source.a, '0')}{/if}</svelte:boundary>{#if is(source.a, '1')}{#snippet s3_0(error, reset)}<i>three {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h3')} failed={s3_0}><Effect f={() => f('e', source.a, '1')} />content</svelte:boundary><Effect f={() => f('new', source.a)} />{#snippet s4_0(error, reset)}<i>four {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h4')} failed={s4_0}><b>{#if true}{f('t4', source.b, '0')}{/if}</b></svelte:boundary>{/if}<Pre f={() => f('last', source.a)} />
