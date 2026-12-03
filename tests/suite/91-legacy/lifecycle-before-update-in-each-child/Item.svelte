<script>
	import { beforeUpdate } from 'svelte';
	export let item;
	let foo = 'XX';
	beforeUpdate(() => {
		foo = item;
	});
</script>

<span>{foo}</span>
