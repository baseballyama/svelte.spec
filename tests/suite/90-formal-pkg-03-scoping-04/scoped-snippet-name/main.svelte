<script>
	import { writable } from 'svelte/store';
	const a = writable(1);
</script>

<div>{#snippet a()}{/snippet}{$a}</div>
