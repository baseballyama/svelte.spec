<script>
	import Child from './Child.svelte';
	let color = 'red';
</script>

<Child --color={color} title="t" {...{ id: 'i' }} />
