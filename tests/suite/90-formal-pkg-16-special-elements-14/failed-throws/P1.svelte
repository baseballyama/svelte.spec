<script>
	import { called, fail, promise } from './lib.js';
</script>

<svelte:boundary><svelte:boundary>{fail('a')}{#snippet failed(v195, v196)}{await promise('late', false, 'late')}{/snippet}</svelte:boundary>{#snippet failed(v197, v198)}<i>A {v197} {called(v198)}</i>{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary>{await promise('b', false, 'b')}{#snippet failed(v199, v200)}{fail('now')}{/snippet}</svelte:boundary>{#snippet failed(v201, v202)}<i>B {v201} {called(v202)}</i>{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary>{await promise('c', false, 'c')}{#snippet failed(v203, v204)}{await promise('later', false, 'later')}{/snippet}</svelte:boundary>{#snippet failed(v205, v206)}<i>C {v205} {called(v206)}</i>{/snippet}</svelte:boundary>
