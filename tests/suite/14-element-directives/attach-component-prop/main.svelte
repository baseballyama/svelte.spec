<script>
	import Child from './Child.svelte';
	const a = () => {};
	const b = () => {};
</script>

<Child title="t" {@attach a} {@attach b} {@attach a} />
