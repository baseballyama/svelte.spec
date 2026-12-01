<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { writable } from 'svelte/store';
	const s = writable(0);
	let n = 0;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<p>{$s} {n}</p>
<button on:click={() => s.update((v) => v + 1)}>s</button>
<button on:click={() => n++}>n</button>
