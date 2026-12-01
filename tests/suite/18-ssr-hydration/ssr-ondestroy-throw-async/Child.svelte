<script>
	import { onDestroy } from 'svelte';
	let { n } = $props();
	onDestroy(() => {
		console.log('destroy ' + n);
		if (n > 0) throw new Error('boom' + n);
	});
</script>

<p>{n}</p>
