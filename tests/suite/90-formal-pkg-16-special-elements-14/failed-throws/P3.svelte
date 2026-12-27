<script>
	import { fail, promise } from './lib.js';
</script>

x<svelte:boundary>{fail('a')}{#snippet failed(v209, v210)}{await promise('out', false, 'out')}{/snippet}</svelte:boundary>
