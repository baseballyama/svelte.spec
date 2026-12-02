<script>
	import HeadNested from './HeadNested.svelte';

	let id = $props.id();
	console.log(id);
</script>

<svelte:head>
	<HeadNested />
</svelte:head>

<p>{id}</p>
