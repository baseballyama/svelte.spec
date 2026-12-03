<script>
	import { onDestroy } from 'svelte';
	export let tag;
	console.log('create B', tag);
	onDestroy(() => console.log('destroy B', tag));
</script>

<p>B {tag}</p>
