<script>
	import { f, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>failed {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={null} failed={s1_0}><b>{#if true}{f('t', source.a, '1')}{/if}</b><Effect f={() => f('e', source.b, '1')} /></svelte:boundary>
