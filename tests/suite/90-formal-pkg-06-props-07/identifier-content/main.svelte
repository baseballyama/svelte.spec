<script>
	import Child from './Child.svelte';
	const o = {"children":1,"a":1};
</script>

<Child {...o} b="2"><b>x</b>{#snippet s()}x{/snippet}</Child>
