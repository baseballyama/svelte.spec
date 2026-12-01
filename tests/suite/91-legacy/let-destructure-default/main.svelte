<script>
	import Child from "./Child.svelte";
</script>

<Child let:x={[e = 1]} let:y={[f = 3]}>{e}{f}</Child>
