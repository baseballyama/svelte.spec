<script>
	import { onDestroy } from 'svelte';
	export let label;
	console.log('create A');
	onDestroy(() => console.log('destroy A'));
</script>

<p>A {label}</p>
