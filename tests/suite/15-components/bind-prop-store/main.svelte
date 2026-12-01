<script>
	import { writable } from 'svelte/store';
	import Input from './Input.svelte';
	const count = writable(1);
	let mode = $state('runes');
</script>

<Input bind:value={$count} />
<p>{$count} {mode}</p>
