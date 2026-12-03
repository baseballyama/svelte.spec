<script>
	import Child from './Child.svelte';
	let x = 1;
	let y = 2;
</script>

<Child a={(x, y)} b="{(x, y)}" {@attach (x, () => {})} />
