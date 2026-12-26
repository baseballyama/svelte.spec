<script>
	import { createAttachmentKey } from 'svelte/attachments';

	const key = createAttachmentKey();
	let n = $state(0);

	const first = () => {
		console.log('first');
		return () => {
			console.log('cleanup first');
			throw new Error('boom');
		};
	};
	const second = (node) => {
		console.log('second', node.isConnected);
		return () => console.log('cleanup second');
	};
</script>

<button onclick={() => n++}>change</button>
<svelte:boundary onerror={(e) => console.log('onerror', e.message)}>
	<p {...{ [key]: n === 0 ? first : second }}>content</p>
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
