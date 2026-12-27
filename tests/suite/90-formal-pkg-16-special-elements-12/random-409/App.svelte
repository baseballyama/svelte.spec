<script>
	import { f, is, source } from './lib.svelte.js';
	import Effect from './Effect.svelte';
</script>

<Effect f={() => f('e0', source.c)} />{#if is(source.b, '1')}<Effect f={() => f('e1', source.b)} />{/if}l2
