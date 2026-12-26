<script>
	import Update from './Update.svelte';
</script>

<p>Update: <svelte:boundary><Update />{#snippet failed(e)}{e.name}{/snippet}</svelte:boundary></p>
