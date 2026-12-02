<script>
	import { writable } from 'svelte/store';
	const store = writable({
		action: (node, text) => {
			node.textContent = text;
			return { update: (t) => (node.textContent = t) };
		}
	});
	const text = writable('mounted');
	const empty = writable(undefined);
</script>

<button onclick={() => text.set('updated')}>update</button>
<div use:$store.action={$text}>server</div>
<p use:$empty?.action>server</p>
