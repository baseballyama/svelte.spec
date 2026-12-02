<script>
	import Child from './Child.svelte';

	let a = $state(1);
	let b = $state(undefined);
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => (b = b === undefined ? 100 : undefined)}>b</button>
<Child {a} {b} />
