<script>
	import { writable } from 'svelte/store';
	const t = writable(1);
</script>

{#snippet $t()}<b>s</b>{/snippet}

{@render $t()}<i>{typeof $t}</i>
