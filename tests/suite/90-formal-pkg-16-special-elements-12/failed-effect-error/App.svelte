<script>
	import { f, handler, is, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('around')} failed={s1_0}><p>p</p>{#snippet s2_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}<Pre f={() => f('pre', source.b, '2')} /><Effect f={() => f('effect', source.c, '0')} /><b>{#if true}{f('text', source.b, '1')}{/if}</b>{#if is(source.b, '0', '3')}if{/if}</i>{/snippet}<svelte:boundary onerror={handler('h', { set: { b: '0', c: '1' } })} failed={s2_0}>{#if true}{f('t', source.a, '1')}{/if}</svelte:boundary></svelte:boundary>
