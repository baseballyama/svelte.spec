<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	let value = 'a';
	let mirror;
	let mirror2;
	beforeUpdate(() => {
		console.log('before', value, mirror2);
		mirror2 = value;
	});
	afterUpdate(() => {
		console.log('after', value, mirror);
		mirror = value;
	});
</script>

<p>{value} {mirror} {mirror2}</p>
<button on:click={() => (value = 'b')}>x</button>
