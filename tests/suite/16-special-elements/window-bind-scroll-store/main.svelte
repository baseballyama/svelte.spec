<script>
	import './window-globals.js';
	import { writable, derived } from 'svelte/store';
	const y = writable(7);
	const squared = derived(y, ($y) => $y * $y);
</script>

<svelte:window bind:scrollY={$y} />
<output>{$y} {$squared}</output>
