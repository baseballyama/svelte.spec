<script>
	import { writable } from 'svelte/store';
	const t = writable(1);
	const r = () => $t;
</script>

{#snippet $t()}<b>s</b>{/snippet}

<i>{r()}</i>
