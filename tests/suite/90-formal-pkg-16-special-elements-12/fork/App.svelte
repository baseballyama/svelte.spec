<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}><b>b</b><svelte:boundary onerror={null} failed={false}>{#if is(source.a, '1')}{#if true}{f('t1', source.a, '1')}{/if}{/if}</svelte:boundary><Effect f={() => f('e1', source.b)} /></svelte:boundary>{#snippet s3_0(error, reset)}<i>two {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s3_0}><u>{#if is(source.b, '0', '1')}u{/if}</u></svelte:boundary>{#if is(source.a, '1')}<q>q</q>{#snippet s4_0(error, reset)}<i>three {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h3')} failed={s4_0}>{#if true}{f('t3', source.a, '1')}{/if}</svelte:boundary>{/if}<Effect f={() => f('e', source.c)} /><p>{#if true}{f('rest', source.c)}{/if}</p>
