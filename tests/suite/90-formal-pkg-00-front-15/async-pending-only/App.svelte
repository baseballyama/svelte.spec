<script>
	import { ok } from './helpers.js';
</script>

a<svelte:boundary>{await ok('never shown')}{#snippet pending()}pending{/snippet}</svelte:boundary>
