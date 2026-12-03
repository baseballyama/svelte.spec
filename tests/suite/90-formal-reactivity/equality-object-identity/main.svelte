<script lang="ts">
	const obj = { a: 1 };
	let x = $state.raw(obj);
	$effect(() => {
		console.log('run ' + x.a);
	});
</script>

<button
	onclick={() => {
		obj.a = 2;
		x = obj;
	}}>same</button
>
<button onclick={() => (x = { a: 3 })}>other</button>
