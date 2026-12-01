<script>
	import Child from './Child.svelte';
	let a;
</script>

<Child bind:answer={a} />
<p>{a}</p>
