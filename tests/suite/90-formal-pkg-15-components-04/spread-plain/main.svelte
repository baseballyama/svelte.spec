<script>
	import Child from './Child.svelte';
	const o = {"a":1,"b":1};
	const steps = [
		() => { o.a = 2; o.b = 2; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child {...o} />
