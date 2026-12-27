<script>
	import { fail, say } from './lib.js';
</script>

<svelte:boundary><svelte:boundary>{fail('a')}{#snippet failed(v235, v236)}{say('not evaluated')}{/snippet}</svelte:boundary>{#snippet failed(v237, v238)}{say('not evaluated')}{/snippet}</svelte:boundary>
