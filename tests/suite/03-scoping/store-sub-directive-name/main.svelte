<script>
	import { writable } from 'svelte/store';
	const store = writable({
		action: (node, text) => {
			node.textContent = text;
		}
	});
	const text = writable('mounted');
</script>

<div use:$store.action={$text}>hello</div>
