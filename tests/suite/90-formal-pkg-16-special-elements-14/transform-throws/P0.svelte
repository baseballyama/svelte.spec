<script>
	import { called, fail, handler, say } from './lib.js';
</script>

<svelte:boundary><svelte:boundary onerror={handler('h')}><svelte:boundary>gone{fail('a')}{#snippet failed(v211, v212)}{say('not evaluated')}{/snippet}</svelte:boundary></svelte:boundary>gone{#snippet failed(v215, v216)}<i>outer {v215} {called(v216)}</i>{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary><svelte:boundary>{fail('b')}{#snippet failed(v217, v218)}{say('not evaluated')}{/snippet}</svelte:boundary>{#snippet failed(v219, v220)}{say('not evaluated')}{/snippet}</svelte:boundary>{#snippet failed(v221, v222)}<i>A {v221} {called(v222)}</i>{/snippet}</svelte:boundary>
