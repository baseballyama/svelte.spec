<script>
	import Child from './Child.svelte';

	let n = $state(0);
	let key = $state(0);
</script>

<button onclick={() => n++}>update</button>
<button onclick={() => key++}>recreate</button>
{#key key}
	<Child {n} />
{/key}
