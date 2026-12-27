<script>
	import { fail, name } from './lib.js';
</script>

x<svelte:boundary>gone{fail('a')}{#snippet failed(v239, v240)}failed {name(v239)}{/snippet}</svelte:boundary><svelte:boundary><svelte:boundary>{fail('b')}{#snippet failed(v241, v242)}inner {name(v241)}{/snippet}</svelte:boundary>{#snippet failed(v243, v244)}failed {name(v243)}{/snippet}</svelte:boundary>
