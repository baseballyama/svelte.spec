<script>
	import A from './A.svelte';
	const components = { A };
	const x = { y: A };
</script>

<components.A /><x.y />
