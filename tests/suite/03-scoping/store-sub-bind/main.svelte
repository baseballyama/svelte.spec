<script>
	import { writable } from 'svelte/store';
	const name = writable('a');
	name.subscribe((v) => console.log(v));
</script>

<input bind:value={$name} />
<p>{$name}</p>
