<script>
	import { called, handler, promise, say } from './lib.js';
</script>

<svelte:boundary><svelte:boundary onerror={handler('h')}><svelte:boundary>gone{await promise('a', false, 'a')}{#snippet failed(v223, v224)}{say('not evaluated')}{/snippet}</svelte:boundary></svelte:boundary>gone{#snippet failed(v227, v228)}<i>outer {v227} {called(v228)}</i>{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary><svelte:boundary>{await promise('b', false, 'b')}{#snippet failed(v229, v230)}{say('not evaluated')}{/snippet}</svelte:boundary>{#snippet failed(v231, v232)}{say('not evaluated')}{/snippet}</svelte:boundary>{#snippet failed(v233, v234)}<i>A {v233} {called(v234)}</i>{/snippet}</svelte:boundary>
