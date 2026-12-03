<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { writable } from 'svelte/store';
	const s = writable(0);
	let n = 0;
	beforeUpdate(() => console.log('B0'));
	afterUpdate(() => console.log('A0'));
</script>

<p>{n} {$s}</p>
<button id="s" on:click={() => s.update((v) => (v + 1) % 3)}>s</button>
<button id="n" on:click={() => (n = (n + 1) % 3)}>n</button>
