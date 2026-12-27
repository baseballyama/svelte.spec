<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

<p>p</p>{#snippet s1_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}><b>{#if true}{f('t', source.a, '1')}{/if}</b><Effect f={() => f('e', source.b)} /></svelte:boundary>
