<script>
	import { name, promise } from './lib.js';
</script>

x<svelte:boundary>gone{await promise('a', false, 'a')}{#snippet failed(v245, v246)}failed {name(v245)}{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary>{await promise('b', false, 'b')}{#snippet failed(v247, v248)}inner {name(v247)}{/snippet}</svelte:boundary>{#snippet failed(v249, v250)}failed {name(v249)}{/snippet}</svelte:boundary>
