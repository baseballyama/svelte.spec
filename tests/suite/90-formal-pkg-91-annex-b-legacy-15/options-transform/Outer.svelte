<svelte:options runes />

<script>
	import { fail } from './h.js';
</script>

<svelte:boundary><svelte:boundary>{fail('in')}{#snippet failed(v0)}<p>{v0}</p>{/snippet}</svelte:boundary>{#snippet failed(v0)}<u>{v0}</u>{/snippet}</svelte:boundary>
