<script>
	import Child from './Child.svelte';
	let n = $state(0);
	$effect(() => {
		console.log('parent ' + n);
	});
</script>

<button onclick={() => n++}>inc</button>
<Child name="first" {n} />
<Child name="second" {n} />
