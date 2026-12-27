<script>
	import { f, source } from './lib.svelte.js';
	import Pre from './Pre.svelte';
</script>

{#if true}{f('t0', source.b, '3')}{/if}<Pre f={() => f('p1', source.a, '3')} />{#if true}{f('t2', source.a)}{/if}
