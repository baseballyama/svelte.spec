<script>
	import { f, source } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

{#if true}{f('t0', source.c, '1')}{/if}<Effect f={() => f('e1', source.a)} />l2
