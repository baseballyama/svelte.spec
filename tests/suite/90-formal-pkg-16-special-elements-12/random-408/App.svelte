<script>
	import { f, source } from './lib.svelte.js';
	import Pre from './Pre.svelte';
	import Effect from './Effect.svelte';
</script>

<b><Effect f={() => f('e0', source.c)} /></b><Pre f={() => f('p1', source.b)} />{#if true}{f('t2', source.c)}{/if}
