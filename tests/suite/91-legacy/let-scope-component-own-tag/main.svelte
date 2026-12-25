<script>
	import Child from './Child.svelte';
	let v = 1;
</script>

<Child let:v set={() => (v = 2)}>{v}</Child>
