<script>
	import { createAttachmentKey } from 'svelte/attachments';
	let show = $state(true);
	const props = {
		class: 'cool',
		[createAttachmentKey()]: (node) => {
			node.textContent = 'attached';
			console.log('attach', node.nodeName);
			return () => console.log('cleanup');
		}
	};
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div {...props}></div>
{/if}
