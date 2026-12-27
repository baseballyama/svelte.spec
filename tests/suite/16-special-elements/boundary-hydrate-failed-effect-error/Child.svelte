<script>
	import Boom from './Boom.svelte';
	let { check, boom = () => {}, log = () => {} } = $props();
</script>

<svelte:boundary onerror={(e) => log('outer ' + e.message)}>
	<svelte:boundary onerror={(e) => log('inner ' + e.message)}>
		<p>{check()}</p>
		{#snippet failed(e)}<p>failed {e.message}</p><Boom {boom} />{/snippet}
	</svelte:boundary>
</svelte:boundary>
