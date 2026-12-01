<script>
	import { createAttachmentKey } from 'svelte/attachments';
	const key = createAttachmentKey();
	const props = {
		class: 'a',
		[key]: (node) => {
			console.log('attached ' + node.tagName);
			return () => console.log('detached');
		}
	};
	let show = $state(true);
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<div {...props}></div>
{/if}
