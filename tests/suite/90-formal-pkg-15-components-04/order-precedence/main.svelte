<script>
	import Child from './Child.svelte';
	const x = {"b":"x","a":"x"};
	const y = {"c":"y","b":"y","d":"y"};
</script>

<Child z="0" a="1" {...x} c="2" {...y} d="3" />
