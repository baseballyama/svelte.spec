<script>
	import { fork } from 'svelte';
	import { createAttachmentKey } from 'svelte/attachments';

	let attach = $state(undefined);
	let forked;

	function on(node) {
		node.setAttribute('data-attached', 'true');
		return () => node.removeAttribute('data-attached');
	}
</script>

<button
	onclick={() => {
		forked = fork(() => {
			attach = attach ? undefined : on;
		});
	}}>fork</button
>
<button onclick={() => forked.commit()}>commit</button>

<p {...{ [createAttachmentKey()]: attach }}>key</p>
<p {@attach attach}>tag</p>
