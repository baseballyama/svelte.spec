<script>
	import Child from './Child.svelte';
	let inner = $state('start');
</script>

<Child
	bind:value={
		() => inner.toUpperCase(),
		(v) => {
			console.log('set ' + v);
			inner = v;
		}
	}
/>
<output>{inner}</output>
