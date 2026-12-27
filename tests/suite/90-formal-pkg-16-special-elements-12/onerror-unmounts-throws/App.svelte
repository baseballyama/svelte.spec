<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('around')} failed={s1_0}><Effect f={() => f('e', source.b)} />{#snippet s2_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h', { unmount: true, error: 'x' })} failed={s2_0}>{#if true}{f('t', source.a, '1')}{/if}</svelte:boundary></svelte:boundary>
