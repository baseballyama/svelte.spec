<script>
	import { onDestroy } from 'svelte';
	let { name, fail = false } = $props();
	console.log(`create ${name}`);
	onDestroy(() => console.log(`destroy ${name}`));
	if (fail) throw new Error('failed');
</script>

<p>{name}</p>
