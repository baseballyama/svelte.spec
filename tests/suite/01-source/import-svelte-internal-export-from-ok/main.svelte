<script module>
	export { tick as t } from 'svelte/internal/client';
</script>

<script>
	let r = $state(0);
</script>

<p>{r}</p>
