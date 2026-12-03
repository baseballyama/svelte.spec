<script>
	import { onDestroy } from 'svelte';
	let { n } = $props();
	onDestroy(() => {
		console.log('destroy ' + n);
		if (n > 0) throw (globalThis.__ssr18_errors.list[globalThis.__ssr18_errors.list.length] = new Error('boom' + n));
	});
</script>

<p>{n}</p>
