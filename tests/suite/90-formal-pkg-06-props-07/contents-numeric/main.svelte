<script>
	import Child from './Child.svelte';
	const o = {"1":"one","2":"two","3":"three","16":"sixteen","0x10":"text","x":"x"};
</script>

<Child {...o} />
