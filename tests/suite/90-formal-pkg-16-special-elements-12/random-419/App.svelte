<script>
	import { f, source } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

<Effect f={() => f('e0', source.a, '1')} />{#if true}{f('t1', source.b, '1')}{/if}{#if true}{f('t2', source.c, '2')}{/if}
