<script>
	let r = $state(0);
	const load = () => import('svelte/internal/client');
</script>

<p>{r}{typeof load}</p>
