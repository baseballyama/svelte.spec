<script>
	import Child from './Child.svelte';

	let object = $state.raw({ count: 0 });
</script>

<Child
	bind:object={
		() => object,
		(v) => {
			console.log('setter', v.count);
			object = v;
		}
	}
/>
<p>{object.count}</p>
