<script>
	import { createAttachmentKey } from 'svelte/attachments';
	const props = { [createAttachmentKey()]: 'not a function', title: 't' };
	function onerror(error) {
		console.log(error instanceof TypeError);
	}
</script>

<svelte:boundary {onerror}>
	<div {...props}></div>
	{#snippet failed()}
		<p>failed</p>
	{/snippet}
</svelte:boundary>
