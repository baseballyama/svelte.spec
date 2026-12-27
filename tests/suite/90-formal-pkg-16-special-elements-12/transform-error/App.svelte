<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>one {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h1')} failed={s1_0}>{#if true}{f('t1', source.a, '1')}{/if}<Effect f={() => f('e1', source.a)} /></svelte:boundary>{#snippet s2_0(error, reset)}<i>two {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h2')} failed={s2_0}><Effect f={() => f('e2', source.b)} /><b>{#if true}{f('t2', source.a, '1')}{/if}</b></svelte:boundary><svelte:boundary onerror={null} failed={false}>{#snippet s4_0(error, reset)}<i>three {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={null} failed={s4_0}>{#if true}{f('t3', source.a, '1')}{/if}</svelte:boundary></svelte:boundary>{#if true}{f('rest', source.b)}{/if}
