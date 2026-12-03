<script>
	import { onDestroy } from 'svelte';
	export let tag;
	console.log('create A', tag);
	onDestroy(() => console.log('destroy A', tag));
</script>

<p>A {tag}</p>
