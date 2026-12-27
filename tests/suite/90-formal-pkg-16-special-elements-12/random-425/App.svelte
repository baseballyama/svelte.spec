<script>
	import { f, source } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<Pre f={() => f('p0', source.a)} /><Effect f={() => f('e1', source.a)} />l2
