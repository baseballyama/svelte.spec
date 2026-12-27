<script>
	import { fail } from './lib.js';
</script>

x<svelte:boundary>{fail('a')}{#snippet failed(v207, v208)}{fail('out')}{/snippet}</svelte:boundary>
