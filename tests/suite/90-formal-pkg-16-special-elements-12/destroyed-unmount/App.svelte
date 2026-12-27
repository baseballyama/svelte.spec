<script>
	import { f, handler, number, source, str } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

{#snippet s1_0(error, reset)}<i>no {str(error)}, reset {number(reset)}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}>{#if true}{f('t', source.a, '0')}{/if}</svelte:boundary><Pre f={() => f('p', source.a)} /><Effect f={() => f('e', source.a)} />
