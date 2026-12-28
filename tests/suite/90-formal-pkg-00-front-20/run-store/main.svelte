<script>
	import { writable } from 'svelte/store';
	const s = writable(1);
	let d;
	$s;
	$: d = $s + 1;
</script>

<button on:click={() => ($s = $s + 4)}>a</button>
<p>{$s}</p>
<p>{d}</p>
