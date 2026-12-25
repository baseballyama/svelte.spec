<script>
	import { getContext } from 'svelte';

	function read(n) {
		return `${getContext('key')} ${n}`;
	}

	const d = $derived(read(await Promise.resolve(1)));
</script>

<p>{d}</p>
