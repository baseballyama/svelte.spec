<svelte:options runes />

<script>
	import Boundaries1 from './Boundaries1.svelte';
</script>

<svelte:boundary><Boundaries1 />{#snippet failed(v0)}<p>{v0}</p>{/snippet}</svelte:boundary><svelte:boundary><i>fine</i>{#snippet failed(v0)}<u>{v0}</u>{/snippet}</svelte:boundary>
